mod inductive;
mod term;
mod wire;

pub(crate) use wire::FORMAT;

use self::{
    inductive::Recursor,
    term::{Node, Term},
    wire::{Artifact, Assumption, Declaration, FOUNDATION, Judgment},
};
use std::{
    cell::Cell,
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};

type Result<T> = std::result::Result<T, String>;

const MAX_BYTES: usize = 1024 * 1024;
const MAX_DECLARATIONS: usize = 4096;
const MAX_WORK: usize = 250_000;
const MAX_REDUCTION_DEPTH: usize = 128;
// Bounded syntactic reflexivity in `Kernel::convert`. Every visited node pair
// charges one tick to the shared work budget and a conversion gives up after
// this many pairs, falling back to the existing path. 64 is the smallest value
// measured to settle every named over-budget artifact; see the design note
// attached to the pull request.
const IDENTICAL_PAIR_LIMIT: usize = 64;

struct Budget(Cell<usize>);

impl Budget {
    fn tick(&self) -> Result<()> {
        let remaining = self.0.get().checked_sub(1).ok_or("work limit exceeded")?;
        self.0.set(remaining);
        Ok(())
    }
}

enum Kind {
    Transparent(Term),
    Theorem,
    Postulate(String),
    Generated,
    Recursor(Rc<Recursor>),
}

struct Entry {
    ty: Term,
    kind: Kind,
    dependencies: BTreeSet<String>,
}

struct Kernel {
    globals: BTreeMap<String, Entry>,
    budget: Budget,
}

impl Kernel {
    fn whnf(&self, mut term: Term, depth: usize) -> Result<Term> {
        if depth >= MAX_REDUCTION_DEPTH {
            return Err("reduction depth limit exceeded".into());
        }
        loop {
            self.budget.tick()?;
            let (head, args) = term.spine();
            let next = match &**head {
                Node::Global { id } => match self.globals.get(id).map(|entry| &entry.kind) {
                    Some(Kind::Transparent(body)) => body.clone().apply(args)?,
                    Some(Kind::Recursor(rec)) => match rec.reduce(self, &args, depth + 1)? {
                        Some(next) => next,
                        None => return Ok(term),
                    },
                    _ => return Ok(term),
                },
                Node::Lambda { body, .. } if !args.is_empty() => body
                    .instantiate(&self.budget, &args[..1])?
                    .apply(args.into_iter().skip(1))?,
                _ => return Ok(term),
            };
            term = next;
        }
    }

    // Conversion compares two terms that are already typed in the same local
    // context: `check` passes the inferred type of a term and the type it was
    // checked against, `inductive` passes two subterms of one constructor field
    // (already accepted by `sort`), and the recursive calls below pass
    // corresponding Pi/Lambda/App children, whose bodies live under the same
    // binders. Identical syntax is therefore the same term in that context, and
    // reflexivity of conversion lets `identical` answer before `whnf`. This
    // adds no rule: every path here still ends in the stock comparison, and
    // typing already happened before `convert` is reached.
    fn convert(&self, left: &Term, right: &Term, depth: usize) -> Result<bool> {
        if depth >= MAX_REDUCTION_DEPTH {
            return Err("conversion depth limit exceeded".into());
        }
        if self.identical(left, right)? {
            return Ok(true);
        }
        let left = self.whnf(left.clone(), 0)?;
        let right = self.whnf(right.clone(), 0)?;
        use Node::*;
        Ok(match (&*left, &*right) {
            (Var { index: a }, Var { index: b }) => a == b,
            (Global { id: a }, Global { id: b }) => a == b,
            (Universe { level: a }, Universe { level: b }) => a == b,
            (Pi { domain: a, body: b }, Pi { domain: c, body: d })
            | (Lambda { domain: a, body: b }, Lambda { domain: c, body: d })
            | (
                App {
                    function: a,
                    argument: b,
                },
                App {
                    function: c,
                    argument: d,
                },
            ) => self.convert(a, c, depth + 1)? && self.convert(b, d, depth + 1)?,
            _ => false,
        })
    }

    // Bounded syntactic reflexivity. Answers `true` only when both terms are
    // identical: same constructor tag, same de Bruijn index, same universe
    // level, and the same full global identifier. Every visited pair, including
    // the one that mismatches and every pair of an abandoned walk, charges one
    // tick to the shared work budget, so the shortcut cannot buy unmetered
    // work and an exhausted budget fails closed. After
    // `IDENTICAL_PAIR_LIMIT` pairs the walk reports "not proven" and the
    // existing conversion path runs; the same happens on a mismatch.
    fn identical(&self, left: &Term, right: &Term) -> Result<bool> {
        let mut pending = vec![(left, right)];
        let mut visited = 0;
        while let Some((left, right)) = pending.pop() {
            if visited == IDENTICAL_PAIR_LIMIT {
                return Ok(false);
            }
            self.budget.tick()?;
            visited += 1;
            use Node::*;
            match (&**left, &**right) {
                (Var { index: a }, Var { index: b }) if a == b => {}
                (Global { id: a }, Global { id: b }) if a == b => {}
                (Universe { level: a }, Universe { level: b }) if a == b => {}
                (Pi { domain: a, body: b }, Pi { domain: c, body: d })
                | (Lambda { domain: a, body: b }, Lambda { domain: c, body: d }) => {
                    pending.push((b, d));
                    pending.push((a, c));
                }
                (
                    App {
                        function: a,
                        argument: b,
                    },
                    App {
                        function: c,
                        argument: d,
                    },
                ) => {
                    pending.push((b, d));
                    pending.push((a, c));
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    fn infer(&self, locals: &mut Vec<Term>, term: &Term) -> Result<Term> {
        self.budget.tick()?;
        use Node::*;
        match &**term {
            Var { index } => {
                let offset = index.checked_add(1).ok_or("local index overflow")?;
                let slot = locals
                    .len()
                    .checked_sub(offset)
                    .ok_or("out-of-scope local")?;
                locals[slot].lift(&self.budget, offset)
            }
            Global { id } => self
                .globals
                .get(id)
                .map(|entry| entry.ty.clone())
                .ok_or_else(|| format!("unknown or forward global {id:?}")),
            Universe { level } => Ok(Term::universe(
                level.checked_add(1).ok_or("universe overflow")?,
            )),
            Pi { domain, body } => {
                let a = self.sort(locals, domain)?;
                locals.push(domain.clone());
                let b = self.sort(locals, body);
                locals.pop();
                Ok(Term::universe(a.max(b?)))
            }
            Lambda { domain, body } => {
                self.sort(locals, domain)?;
                locals.push(domain.clone());
                let target = self.infer(locals, body);
                locals.pop();
                Term::pi(domain.clone(), target?)
            }
            App { function, argument } => {
                let function_type = self.whnf(self.infer(locals, function)?, 0)?;
                let Pi { domain, body } = &*function_type else {
                    return Err("application requires a Pi type".into());
                };
                self.check(locals, argument, domain)?;
                body.instantiate(&self.budget, &[argument.clone()])
            }
        }
    }

    fn sort(&self, locals: &mut Vec<Term>, ty: &Term) -> Result<u32> {
        match &*self.whnf(self.infer(locals, ty)?, 0)? {
            Node::Universe { level } => Ok(*level),
            _ => Err("expected a type in a universe".into()),
        }
    }

    fn check(&self, locals: &mut Vec<Term>, term: &Term, expected: &Term) -> Result<()> {
        // Both sides of this conversion were just given a type in `locals`:
        // `infer` ran to completion on `term`, and `expected` is a domain or a
        // declared type already checked in the same context.
        if self.convert(&self.infer(locals, term)?, expected, 0)? {
            Ok(())
        } else {
            Err("type mismatch".into())
        }
    }

    fn dependencies(&self, terms: &[Term]) -> Result<BTreeSet<String>> {
        let mut deps = BTreeSet::new();
        for term in terms {
            term.visit_globals(&self.budget, &mut |id| {
                deps.insert(id.into());
            })?;
        }
        Ok(deps)
    }

    fn fresh(&self, id: &str) -> Result<()> {
        if id.is_empty() || id.len() > 128 || self.globals.contains_key(id) {
            return Err(format!("invalid or duplicate global ID {id:?}"));
        }
        Ok(())
    }

    fn ordinary(&mut self, id: String, ty: Term, kind: Kind, proof: Option<Term>) -> Result<()> {
        self.fresh(&id)?;
        self.sort(&mut Vec::new(), &ty)?;
        let mut dependencies = self.dependencies(&[ty.clone()])?;
        if let Some(proof) = proof {
            self.check(&mut Vec::new(), &proof, &ty)?;
            dependencies.extend(self.dependencies(&[proof])?);
        }
        self.globals.insert(
            id,
            Entry {
                ty,
                kind,
                dependencies,
            },
        );
        Ok(())
    }

    fn assumptions(&self, target: &str) -> Result<Vec<Assumption>> {
        let mut visited = BTreeSet::new();
        let mut assumed = BTreeMap::new();
        let mut pending = vec![target];
        while let Some(id) = pending.pop() {
            self.budget.tick()?;
            if !visited.insert(id) {
                continue;
            }
            let entry = self.globals.get(id).ok_or("unknown dependency")?;
            pending.extend(entry.dependencies.iter().map(String::as_str));
            if let Kind::Postulate(origin) = &entry.kind {
                assumed.insert(
                    id,
                    Assumption {
                        id: id.into(),
                        origin: origin.clone(),
                        r#type: entry.ty.clone(),
                    },
                );
            }
        }
        Ok(assumed.into_values().collect())
    }
}

pub(crate) fn verify(bytes: &[u8], strict: bool) -> Result<Judgment> {
    if bytes.len() > MAX_BYTES {
        return Err("v2 artifact byte limit exceeded".into());
    }
    let artifact: Artifact =
        serde_json::from_slice(bytes).map_err(|error| format!("malformed v2 artifact: {error}"))?;
    if artifact.format != FORMAT || artifact.foundation != FOUNDATION {
        return Err("unsupported artifact format or foundation".into());
    }
    if artifact.declarations.len() > MAX_DECLARATIONS {
        return Err("declaration limit exceeded".into());
    }
    let mut kernel = Kernel {
        globals: BTreeMap::new(),
        budget: Budget(Cell::new(MAX_WORK)),
    };
    for (position, declaration) in artifact.declarations.into_iter().enumerate() {
        use Declaration::*;
        let result = match declaration {
            Definition { id, r#type, body } => {
                kernel.ordinary(id, r#type, Kind::Transparent(body.clone()), Some(body))
            }
            Theorem { id, r#type, body } => kernel.ordinary(id, r#type, Kind::Theorem, Some(body)),
            Postulate { id, r#type, origin } if !origin.trim().is_empty() => {
                kernel.ordinary(id, r#type, Kind::Postulate(origin), None)
            }
            Postulate { .. } => Err("postulate origin is required".into()),
            Inductive {
                id,
                parameters,
                indices,
                sort,
                constructors,
                eliminators,
            } => kernel.inductive(id, parameters, indices, sort, constructors, eliminators),
        };
        result.map_err(|error| format!("declaration {position}: {error}"))?;
    }
    let entry = kernel
        .globals
        .get(&artifact.target)
        .ok_or("unknown target")?;
    if !matches!(entry.kind, Kind::Theorem) {
        return Err("target must be a checked theorem".into());
    }
    let assumptions = kernel.assumptions(&artifact.target)?;
    Ok(Judgment {
        protocol_version: 2,
        format: FORMAT,
        foundation: FOUNDATION,
        status: if strict && !assumptions.is_empty() {
            "policy_denied"
        } else {
            "verified"
        },
        target: artifact.target,
        r#type: entry.ty.clone(),
        assumptions,
        unverified_program_ref: artifact.program_ref,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kernel(work: usize) -> Kernel {
        Kernel {
            globals: BTreeMap::new(),
            budget: Budget(Cell::new(work)),
        }
    }

    fn spent(kernel: &Kernel, work: usize) -> usize {
        work - kernel.budget.0.get()
    }

    // `size` nodes: `f (f (... f))`, every leaf the same global.
    fn chain(size: usize) -> Term {
        let mut term = Term::global("f");
        for _ in 1..size {
            term = Term::new(Node::App {
                function: term,
                argument: Term::global("f"),
            })
            .unwrap();
        }
        term
    }

    fn app(function: Term, argument: Term) -> Term {
        Term::new(Node::App { function, argument }).unwrap()
    }

    #[test]
    fn reflexivity_charges_one_tick_per_visited_pair() {
        let kernel = kernel(1_000);
        let term = chain(5);
        assert!(kernel.convert(&term, &term, 0).unwrap());
        // The shortcut returns before WHNF and every visited pair was charged.
        // `chain(n)` has 2n - 1 nodes: n App nodes and n Globals for n > 0.
        assert_eq!(spent(&kernel, 1_000), 2 * 5 - 1);
    }

    #[test]
    fn reflexivity_meters_a_failed_walk() {
        let kernel = kernel(1_000);
        let left = app(chain(4), Term::global("a"));
        let right = app(chain(4), Term::global("b"));
        assert!(!kernel.identical(&left, &right).unwrap());
        // Two Global leaves, one root App, and the 2 * 4 - 1 nodes of the shared
        // prefix; the mismatching pair is charged too.
        assert_eq!(spent(&kernel, 1_000), 2 * 4 - 1 + 1 + 1);
    }

    #[test]
    fn reflexivity_gives_up_at_the_pair_limit_and_falls_back() {
        let kernel = kernel(100_000);
        let term = chain(70);
        assert!(!kernel.identical(&term, &term).unwrap());
        assert_eq!(spent(&kernel, 100_000), IDENTICAL_PAIR_LIMIT);
        // The stock path still decides the same conversion.
        assert!(kernel.convert(&term, &term, 0).unwrap());
        assert!(spent(&kernel, 100_000) > IDENTICAL_PAIR_LIMIT);
    }

    #[test]
    fn reflexivity_fails_closed_when_the_budget_is_exhausted() {
        let kernel = kernel(3);
        let term = chain(5);
        let error = kernel.convert(&term, &term, 0).unwrap_err();
        assert!(error.contains("work limit exceeded"), "{error}");
    }

    #[test]
    fn reflexivity_keeps_the_conversion_depth_guard_first() {
        let kernel = kernel(1_000);
        let term = Term::global("f");
        let error = kernel
            .convert(&term, &term, MAX_REDUCTION_DEPTH)
            .unwrap_err();
        assert!(error.contains("conversion depth limit exceeded"), "{error}");
        assert_eq!(spent(&kernel, 1_000), 0);
    }

    #[test]
    fn reflexivity_compares_tags_indices_levels_and_full_identifiers() {
        let kernel = kernel(100_000);
        let var = Term::var(1);
        let other_var = Term::var(0);
        let universe = Term::universe(0);
        let other_universe = Term::universe(1);
        let global = Term::global("add");
        let same_prefix = Term::global("add ");
        let other_case = Term::global("Add");
        let pi = Term::pi(Term::global("Nat"), var.clone()).unwrap();
        let lambda = Term::new(Node::Lambda {
            domain: Term::global("Nat"),
            body: var.clone(),
        })
        .unwrap();
        let other_lambda = Term::new(Node::Lambda {
            domain: Term::global("Nat"),
            body: other_var.clone(),
        })
        .unwrap();
        let swapped = app(other_var.clone(), global.clone());

        for (left, right) in [
            (&var, &other_var),
            (&universe, &other_universe),
            (&global, &same_prefix),
            (&global, &other_case),
            (&pi, &lambda),
            (&lambda, &other_lambda),
            (&app(global.clone(), var.clone()), &swapped),
        ] {
            assert!(!kernel.identical(left, right).unwrap());
        }
        assert!(kernel.identical(&var, &var).unwrap());
        assert!(kernel.identical(&universe, &universe).unwrap());
        assert!(kernel.identical(&global, &global).unwrap());
        assert!(kernel.identical(&lambda, &lambda).unwrap());
        assert!(kernel.identical(&pi, &pi).unwrap());
    }

    #[test]
    fn reflexivity_keeps_shadowed_binders_apart() {
        let kernel = kernel(100_000);
        // Under two corresponding binders, index 0 and index 1 mean different
        // variables even though both terms are well scoped.
        let inner = Term::pi(Term::global("Nat"), Term::var(1)).unwrap();
        let outer = Term::pi(Term::global("Nat"), inner.clone()).unwrap();
        let shifted = Term::pi(
            Term::global("Nat"),
            Term::pi(Term::global("Nat"), Term::var(0)).unwrap(),
        )
        .unwrap();
        assert!(kernel.identical(&outer, &outer).unwrap());
        assert!(!kernel.identical(&outer, &shifted).unwrap());
        // Same shape, same indices, same domains: identical under the same
        // extension of the local context.
        assert!(kernel.identical(&shifted, &shifted).unwrap());
    }
}
