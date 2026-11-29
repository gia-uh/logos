use super::{
    Entry, Kernel, Kind, Result,
    term::{Node, Term},
    wire::{Constructor, Eliminator},
};
use std::{collections::BTreeSet, rc::Rc};

const MAX_TELESCOPE: usize = 32;

struct CheckedConstructor {
    id: String,
    fields: Vec<Term>,
    indices: Vec<Term>,
    recursive: Vec<(usize, Vec<Term>)>,
}

pub(super) struct Recursor {
    id: String,
    parameters: usize,
    indices: usize,
    constructors: Rc<[CheckedConstructor]>,
}

fn close(domains: &[Term], mut result: Term) -> Result<Term> {
    for domain in domains.iter().rev() {
        result = Term::pi(domain.clone(), result)?;
    }
    Ok(result)
}

fn local(position: usize, size: usize) -> Term {
    Term::var(size - 1 - position)
}

fn locals(positions: impl IntoIterator<Item = usize>, size: usize) -> Vec<Term> {
    positions
        .into_iter()
        .map(|position| local(position, size))
        .collect()
}

impl Kernel {
    fn occurrences(&self, term: &Term, family: &str) -> Result<usize> {
        let mut count = 0;
        term.visit_globals(&self.budget, &mut |id| count += usize::from(id == family))?;
        Ok(count)
    }

    pub(super) fn inductive(
        &mut self,
        id: String,
        parameters: Vec<Term>,
        indices: Vec<Term>,
        sort: u32,
        constructors: Vec<Constructor>,
        eliminators: Vec<Eliminator>,
    ) -> Result<()> {
        let p = parameters.len();
        let n = indices.len();
        if p + n > MAX_TELESCOPE
            || constructors.len() > MAX_TELESCOPE
            || eliminators.len() > MAX_TELESCOPE
        {
            return Err("inductive block limit exceeded".into());
        }
        let mut names = BTreeSet::new();
        for name in std::iter::once(&id)
            .chain(constructors.iter().map(|ctor| &ctor.id))
            .chain(eliminators.iter().map(|rec| &rec.id))
        {
            self.fresh(name)?;
            if !names.insert(name.clone()) {
                return Err(format!("duplicate inductive block ID {name:?}"));
            }
        }
        let header = [parameters.as_slice(), indices.as_slice()].concat();
        let family_ty = close(&header, Term::universe(sort))?;
        self.sort(&mut Vec::new(), &family_ty)?;
        let mut dependencies = self.dependencies(&header)?;
        self.globals.insert(
            id.clone(),
            Entry {
                ty: family_ty,
                kind: Kind::Generated,
                dependencies: BTreeSet::new(),
            },
        );

        let mut checked = Vec::new();
        let mut signatures = Vec::new();
        for ctor in constructors {
            if p + ctor.fields.len() > MAX_TELESCOPE || ctor.indices.len() != n {
                return Err("constructor telescope limit or result index arity".into());
            }
            let mut context = parameters.clone();
            let mut recursive = Vec::new();
            for (position, field) in ctor.fields.iter().enumerate() {
                if self.sort(&mut context, field)? > sort {
                    return Err("stored field exceeds family universe".into());
                }
                let occurrences = self.occurrences(field, &id)?;
                let normalized = self.whnf(field.clone(), 0)?;
                if occurrences != 0 {
                    let (head, args) = normalized.spine();
                    if occurrences != 1
                        || !matches!(&**head, Node::Global { id: name } if name == &id)
                        || args.len() != p + n
                    {
                        return Err("only direct recursive fields are permitted".into());
                    }
                    for (parameter, argument) in args[..p].iter().enumerate() {
                        let uniform = local(parameter, context.len());
                        // `argument` and `uniform` are both typed in the
                        // constructor context, so identical syntax is the same
                        // term for the reflexivity shortcut in `convert`.
                        if self.occurrences(argument, &id)? != 0
                            || !self.convert(argument, &uniform, 0)?
                        {
                            return Err("recursive field parameters must be uniform".into());
                        }
                    }
                    for index in &args[p..] {
                        if self.occurrences(index, &id)? != 0 {
                            return Err("family occurrence in a recursive field index".into());
                        }
                    }
                    recursive.push((position, args[p..].to_vec()));
                }
                context.push(field.clone());
            }
            for index in &ctor.indices {
                if self.occurrences(index, &id)? != 0 {
                    return Err("family occurrence in a constructor result index".into());
                }
            }
            let result = Term::global(&id).apply(
                locals(0..p, context.len())
                    .into_iter()
                    .chain(ctor.indices.iter().cloned()),
            )?;
            let signature = close(&context, result)?;
            self.sort(&mut Vec::new(), &signature)?;
            dependencies.extend(self.dependencies(std::slice::from_ref(&signature))?);
            for (_, args) in &recursive {
                dependencies.extend(self.dependencies(args)?);
            }
            signatures.push((ctor.id.clone(), signature));
            checked.push(CheckedConstructor {
                id: ctor.id,
                fields: ctor.fields,
                indices: ctor.indices,
                recursive,
            });
        }
        dependencies.remove(&id);
        // Every generated global depends on the validated family block.
        self.globals
            .get_mut(&id)
            .ok_or("missing family")?
            .dependencies = dependencies;
        for (name, ty) in signatures {
            self.globals.insert(
                name,
                Entry {
                    ty,
                    kind: Kind::Generated,
                    dependencies: BTreeSet::from([id.clone()]),
                },
            );
        }
        let constructors: Rc<[CheckedConstructor]> = checked.into();
        for rec in eliminators {
            let ty = self.recursor_type(&id, &parameters, &indices, &constructors, rec.sort)?;
            self.sort(&mut Vec::new(), &ty)?;
            let dependencies = self.dependencies(std::slice::from_ref(&ty))?;
            let descriptor = Recursor {
                id: rec.id.clone(),
                parameters: p,
                indices: n,
                constructors: constructors.clone(),
            };
            self.globals.insert(
                rec.id,
                Entry {
                    ty,
                    kind: Kind::Recursor(Rc::new(descriptor)),
                    dependencies,
                },
            );
        }
        Ok(())
    }

    fn recursor_type(
        &self,
        family: &str,
        parameters: &[Term],
        indices: &[Term],
        constructors: &[CheckedConstructor],
        sort: u32,
    ) -> Result<Term> {
        let p = parameters.len();
        let n = indices.len();
        let scrutinee = Term::global(family).apply(locals(0..p + n, p + n))?;
        let motive = close(indices, Term::pi(scrutinee, Term::universe(sort))?)?;
        let mut outer = parameters.to_vec();
        outer.push(motive);
        for ctor in constructors {
            let first_field = outer.len();
            let m = ctor.fields.len();
            let mut method = Vec::new();
            for (k, field) in ctor.fields.iter().enumerate() {
                let current = first_field + k;
                let args = locals((0..p).chain(first_field..current), current);
                method.push(field.instantiate(&self.budget, &args)?);
            }
            for (k, indices) in &ctor.recursive {
                let current = first_field + method.len();
                let args = locals((0..p).chain(first_field..first_field + k), current);
                let indices = self.instantiate_indices(indices, &args)?;
                method.push(
                    local(p, current)
                        .apply(indices.into_iter().chain([local(first_field + k, current)]))?,
                );
            }
            let current = first_field + method.len();
            let args = locals((0..p).chain(first_field..first_field + m), current);
            let indices = self.instantiate_indices(&ctor.indices, &args)?;
            let value = Term::global(&ctor.id).apply(args)?;
            let result = local(p, current).apply(indices.into_iter().chain([value]))?;
            outer.push(close(&method, result)?);
        }
        let first_index = outer.len();
        for index in indices {
            let current = outer.len();
            let args = locals((0..p).chain(first_index..current), current);
            outer.push(index.instantiate(&self.budget, &args)?);
        }
        let current = outer.len();
        let scrutinee =
            Term::global(family).apply(locals((0..p).chain(first_index..current), current))?;
        outer.push(scrutinee);
        let current = outer.len();
        let result = local(p, current).apply(locals(first_index..current, current))?;
        close(&outer, result)
    }

    fn instantiate_indices(&self, indices: &[Term], args: &[Term]) -> Result<Vec<Term>> {
        indices
            .iter()
            .map(|index| index.instantiate(&self.budget, args))
            .collect()
    }
}

impl Recursor {
    pub(super) fn reduce(
        &self,
        kernel: &Kernel,
        args: &[Term],
        depth: usize,
    ) -> Result<Option<Term>> {
        let p = self.parameters;
        let first_index = p + 1 + self.constructors.len();
        let scrutinee = first_index + self.indices;
        if args.len() <= scrutinee {
            return Ok(None);
        }
        let value = kernel.whnf(args[scrutinee].clone(), depth)?;
        let (head, fields) = value.spine();
        let Node::Global { id } = &**head else {
            return Ok(None);
        };
        let Some((method, ctor)) = self
            .constructors
            .iter()
            .enumerate()
            .find(|(_, ctor)| ctor.id == *id)
        else {
            return Ok(None);
        };
        if fields.len() != p + ctor.fields.len() {
            return Ok(None);
        }
        let mut method_args = fields[p..].to_vec();
        for (position, indices) in &ctor.recursive {
            let indices = kernel.instantiate_indices(indices, &fields[..p + position])?;
            let induction = Term::global(&self.id).apply(
                args[..first_index]
                    .iter()
                    .cloned()
                    .chain(indices)
                    .chain([fields[p + position].clone()]),
            )?;
            method_args.push(induction);
        }
        args[p + 1 + method]
            .clone()
            .apply(
                method_args
                    .into_iter()
                    .chain(args[scrutinee + 1..].iter().cloned()),
            )
            .map(Some)
    }
}
