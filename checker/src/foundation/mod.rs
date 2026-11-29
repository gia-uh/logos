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
// Bounded congruence in `Kernel::convert`. The attempt inspects at most this
// many node pairs, and only runs on terms whose syntactic height is at most
// `CONGRUENCE_HEIGHT_LIMIT`. Every visited pair charges one tick to the shared
// work budget. A pair the attempt cannot settle falls back to the stock
// comparison, so these bounds only limit how much speculative work a mismatch
// can buy; they never decide a conversion by themselves. The values were
// measured against the named over-budget artifacts and a near-bound graph
// family; see the design note attached to the pull request.
const CONGRUENCE_PAIR_LIMIT: usize = 24;
const CONGRUENCE_HEIGHT_LIMIT: u16 = 8;
// Fuel for the whole speculative attempt, including every `whnf`,
// `instantiate` and nested conversion it calls. When the fuel runs out the
// attempt is abandoned and the stock path runs; the ticks it already spent
// remain charged to the shared budget. 64 is enough for every named gain and
// keeps the near-bound graph family below the limit; a nested comparison such
// as the unused-index family reaches the cap and falls through instead of
// spending the global budget.
const CONGRUENCE_FUEL_LIMIT: usize = 64;
const CONGRUENCE_FUEL_EXHAUSTED: &str = "congruence fuel exhausted";

struct Budget {
    remaining: Cell<usize>,
    speculation: Cell<Option<usize>>,
}

impl Budget {
    fn new(work: usize) -> Self {
        Self {
            remaining: Cell::new(work),
            speculation: Cell::new(None),
        }
    }

    fn tick(&self) -> Result<()> {
        if let Some(fuel) = self.speculation.get() {
            if fuel == 0 {
                return Err(CONGRUENCE_FUEL_EXHAUSTED.into());
            }
            self.speculation.set(Some(fuel - 1));
        }
        let remaining = self
            .remaining
            .get()
            .checked_sub(1)
            .ok_or("work limit exceeded")?;
        self.remaining.set(remaining);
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
    // binders. Before reducing either side, try the same conversion relation
    // one level down: corresponding Pi/Lambda/App children are convertible
    // whenever the children are, so proving the children settles the parent
    // without WHNF. This adds no rule; it is the congruence case of the stock
    // comparison applied before reduction, and a bounded attempt that cannot
    // settle the pair falls through to the stock path below. Typing already
    // happened before `convert` is reached.
    fn convert(&self, left: &Term, right: &Term, depth: usize) -> Result<bool> {
        if depth >= MAX_REDUCTION_DEPTH {
            return Err("conversion depth limit exceeded".into());
        }
        if left.height().max(right.height()) <= CONGRUENCE_HEIGHT_LIMIT {
            let started = self.budget.speculation.get().is_none();
            if started {
                self.budget.speculation.set(Some(CONGRUENCE_FUEL_LIMIT));
            }
            let mut budget = CONGRUENCE_PAIR_LIMIT;
            let attempt = self.congruent(left, right, depth, &mut budget);
            if started {
                self.budget.speculation.set(None);
            }
            match attempt {
                Ok(true) => return Ok(true),
                Ok(false) => {}
                Err(error) if started && error == CONGRUENCE_FUEL_EXHAUSTED => {}
                Err(error) => return Err(error),
            }
        }
        self.convert_stock(left, right, depth)
    }

    // Bounded congruence. Returns `true` only when every corresponding pair is
    // either the same atom or itself settled. At a pair whose heads differ, the
    // stock comparison decides that pair; if it fails, the parent attempt fails
    // and `convert` runs the stock path on the whole pair. Every inspected pair
    // charges one tick, including the pair that reaches the limit or mismatches,
    // so a failed attempt cannot hide unmetered work.
    fn congruent(
        &self,
        left: &Term,
        right: &Term,
        depth: usize,
        budget: &mut usize,
    ) -> Result<bool> {
        if *budget == 0 {
            return Ok(false);
        }
        if depth >= MAX_REDUCTION_DEPTH {
            return Err("conversion depth limit exceeded".into());
        }
        *budget -= 1;
        self.budget.tick()?;
        use Node::*;
        match (&**left, &**right) {
            (Var { index: a }, Var { index: b }) if a == b => Ok(true),
            (Global { id: a }, Global { id: b }) if a == b => Ok(true),
            (Universe { level: a }, Universe { level: b }) if a == b => Ok(true),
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
            ) => Ok(self.congruent(a, c, depth + 1, budget)?
                && self.congruent(b, d, depth + 1, budget)?),
            _ => self.convert_stock(left, right, depth),
        }
    }

    fn convert_stock(&self, left: &Term, right: &Term, depth: usize) -> Result<bool> {
        if depth >= MAX_REDUCTION_DEPTH {
            return Err("conversion depth limit exceeded".into());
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
        budget: Budget::new(MAX_WORK),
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
            budget: Budget::new(work),
        }
    }

    fn spent(kernel: &Kernel, work: usize) -> usize {
        work - kernel.budget.remaining.get()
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

    // A full binary tree of `F` applications, height `2 * depth + 1`.
    fn tree(depth: usize) -> Term {
        if depth == 0 {
            return Term::global("Nat");
        }
        let child = tree(depth - 1);
        app(app(Term::global("F"), child.clone()), child)
    }

    fn transparent(kernel: &mut Kernel, id: &str, ty: Term, body: Term) {
        kernel.globals.insert(
            id.into(),
            Entry {
                ty,
                kind: Kind::Transparent(body),
                dependencies: BTreeSet::new(),
            },
        );
    }

    #[test]
    fn congruence_charges_one_tick_per_visited_pair() {
        let kernel = kernel(1_000);
        let term = chain(5);
        assert!(kernel.convert(&term, &term, 0).unwrap());
        // The attempt returns before WHNF and every visited pair was charged.
        // `chain(n)` has 2n - 1 nodes: n App nodes and n Globals for n > 0.
        assert_eq!(spent(&kernel, 1_000), 2 * 5 - 1);
    }

    #[test]
    fn congruence_meters_a_failed_walk() {
        let kernel = kernel(1_000);
        let left = app(chain(4), Term::global("a"));
        let right = app(chain(4), Term::global("b"));
        let mut budget = CONGRUENCE_PAIR_LIMIT;
        assert!(!kernel.congruent(&left, &right, 0, &mut budget).unwrap());
        // The shared 2 * 4 - 1 prefix, the root pair, the inspected Global
        // pair, and the two WHNF ticks that decide it.
        assert_eq!(spent(&kernel, 1_000), 2 * 4 - 1 + 1 + 1 + 2);
    }

    #[test]
    fn congruence_gives_up_at_the_pair_limit_and_falls_back() {
        // Height 8 but 31 nodes, so the 24-pair budget runs out before the
        // structure is proved. Exactly the budget leaves nothing for the stock
        // path, which fails closed.
        let exhausted = kernel(CONGRUENCE_PAIR_LIMIT);
        let term = app(tree(3), tree(3));
        let error = exhausted.convert(&term, &term, 0).unwrap_err();
        assert!(error.contains("work limit exceeded"), "{error}");

        // With room left, the stock path still decides the same conversion.
        let kernel = kernel(100_000);
        assert!(kernel.convert(&term, &term, 0).unwrap());
        assert!(spent(&kernel, 100_000) > CONGRUENCE_PAIR_LIMIT);
    }

    #[test]
    fn congruence_fails_closed_when_the_budget_is_exhausted() {
        let kernel = kernel(3);
        let term = chain(5);
        let error = kernel.convert(&term, &term, 0).unwrap_err();
        assert!(error.contains("work limit exceeded"), "{error}");
    }

    #[test]
    fn congruence_keeps_the_conversion_depth_guard_first() {
        let kernel = kernel(1_000);
        let term = Term::global("f");
        let error = kernel
            .convert(&term, &term, MAX_REDUCTION_DEPTH)
            .unwrap_err();
        assert!(error.contains("conversion depth limit exceeded"), "{error}");
        assert_eq!(spent(&kernel, 1_000), 0);
    }

    #[test]
    fn congruence_compares_tags_indices_levels_and_full_identifiers() {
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
            assert!(!kernel.convert(left, right, 0).unwrap());
        }
        assert!(kernel.convert(&var, &var, 0).unwrap());
        assert!(kernel.convert(&universe, &universe, 0).unwrap());
        assert!(kernel.convert(&global, &global, 0).unwrap());
        assert!(kernel.convert(&lambda, &lambda, 0).unwrap());
        assert!(kernel.convert(&pi, &pi, 0).unwrap());
    }

    #[test]
    fn congruence_keeps_shadowed_binders_apart() {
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
        assert!(kernel.convert(&outer, &outer, 0).unwrap());
        assert!(!kernel.convert(&outer, &shifted, 0).unwrap());
        // Same shape, same indices, same domains: identical under the same
        // extension of the local context.
        assert!(kernel.convert(&shifted, &shifted, 0).unwrap());
    }

    #[test]
    fn congruence_leaves_tall_terms_to_the_stock_path() {
        // `chain(9)` is one level above the height limit. Its own congruence
        // walk would cost exactly 2 * 9 - 1 ticks and settle it; the guard must
        // refuse that walk, so a budget of that size reaches the stock path and
        // fails closed.
        let term = chain(9);
        let exhausted = kernel(2 * 9 - 1);
        let error = exhausted.convert(&term, &term, 0).unwrap_err();
        assert!(error.contains("work limit exceeded"), "{error}");

        // With room, the stock path settles it, and the height-eight child
        // still gets the congruence shortcut: 2 WHNF ticks at the root, the
        // 15-node child walk, and the 1-tick Global leaf.
        let kernel = kernel(1_000);
        assert!(kernel.convert(&term, &term, 0).unwrap());
        assert_eq!(spent(&kernel, 1_000), 2 + (2 * 8 - 1) + 1);
    }

    #[test]
    fn congruence_settles_an_application_without_unfolding_its_head() {
        let mut kernel = kernel(100);
        let nat = Term::global("Nat");
        transparent(
            &mut kernel,
            "identity",
            Term::pi(nat.clone(), nat.clone()).unwrap(),
            Term::new(Node::Lambda {
                domain: nat.clone(),
                body: Term::var(0),
            })
            .unwrap(),
        );
        // `loop : Nat` unfolds to `loop zero`, then `loop zero zero`, without
        // ever reaching a normal form. The conversion below must not unfold it.
        transparent(
            &mut kernel,
            "loop",
            nat,
            app(Term::global("loop"), Term::global("zero")),
        );
        let left = app(
            Term::global("loop"),
            app(Term::global("identity"), Term::global("zero")),
        );
        let right = app(Term::global("loop"), Term::global("zero"));
        assert!(kernel.convert(&left, &right, 0).unwrap());
        assert!(spent(&kernel, 100) < 10);
    }

    #[test]
    fn congruence_bounds_the_whole_speculative_computation() {
        let mut kernel = kernel(1_000);
        let nat = Term::global("Nat");
        // A lambda that erases its argument, and a global whose unfolding
        // grows without a normal form. The argument pair must not run the
        // unbounded stock comparison inside the speculative attempt.
        let erase = Term::new(Node::Lambda {
            domain: nat.clone(),
            body: nat.clone(),
        })
        .unwrap();
        transparent(
            &mut kernel,
            "loop",
            nat,
            app(Term::global("loop"), Term::global("zero")),
        );
        let left = app(erase.clone(), Term::global("loop"));
        let right = app(erase, Term::global("zero"));
        assert!(kernel.convert(&left, &right, 0).unwrap());
        // The attempt spent its fuel and was abandoned; the stock path then
        // erased the argument. Everything remains charged.
        assert!(spent(&kernel, 1_000) >= CONGRUENCE_FUEL_LIMIT);
        assert!(spent(&kernel, 1_000) < CONGRUENCE_FUEL_LIMIT + 100);
    }
}
