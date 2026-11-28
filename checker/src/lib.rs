//! Verification for the first portable Logos proof fragment.
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};

pub const FORMAT: &str = "logos-proof-v1";
pub const THEORY: &str = "logos-core-v1";
pub const PROTOCOL_VERSION: u32 = 1;

mod linear;
mod program;
mod syntax;
mod trace;

pub use syntax::{CORE_LAWS, Function, LawSpec, Proposition, Sort};
use syntax::{
    Functions, convert, instantiate_bounded, instantiate_law, instantiate_predicate, integer,
    law_arg_sorts, law_formals,
};
pub use trace::Context as TraceContext;
use trace::{
    Conversion, LawApplication, LocalHypothesis, Provenance, Substitution, Variable,
    rule_explanation,
};

#[derive(Clone, Deserialize)]
#[serde(tag = "tag", rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum Evidence {
    ImpliesIntro {
        binder: String,
        premise: Proposition,
        body: Box<Self>,
    },
    ImpliesElim {
        implication: Box<Self>,
        premise: Box<Self>,
    },
    OrIntroL {
        proof: Box<Self>,
        other: Proposition,
    },
    OrIntroR {
        proof: Box<Self>,
        other: Proposition,
    },
    OrElim {
        proof: Box<Self>,
        binder: String,
        left: Box<Self>,
        right: Box<Self>,
    },
    NotIntro {
        proof: Box<Self>,
    },
    NotElim {
        negation: Box<Self>,
        premise: Box<Self>,
    },
    ExFalso {
        proof: Box<Self>,
        conclusion: Proposition,
    },
    HypRef {
        binder: String,
    },
    AxiomRef {
        id: String,
    },
    TheoremRef {
        id: String,
    },
    AndIntro {
        left: Box<Self>,
        right: Box<Self>,
    },
    AndElimL {
        proof: Box<Self>,
    },
    AndElimR {
        proof: Box<Self>,
    },
    Refl {
        term: Proposition,
    },
    Symm {
        proof: Box<Self>,
    },
    Trans {
        left: Box<Self>,
        right: Box<Self>,
    },
    Congr {
        context: Proposition,
        proof: Box<Self>,
    },
    ForallIntro {
        name: String,
        sort: Sort,
        body: Box<Self>,
    },
    ForallElim {
        proof: Box<Self>,
        term: Proposition,
    },
    ExistsIntro {
        goal: Proposition,
        witness: Proposition,
        proof: Box<Self>,
    },
    ExistsElim {
        proof: Box<Self>,
        name: String,
        binder: String,
        body: Box<Self>,
    },
    EqSubst {
        equality: Box<Self>,
        context: Proposition,
        proof: Box<Self>,
    },
    Induction {
        bound: Proposition,
        name: String,
        predicate: Proposition,
        base: Box<Self>,
        step: Box<Self>,
    },
    Least {
        bound: Proposition,
        name: String,
        predicate: Proposition,
        nonempty: Box<Self>,
    },
    RecursorBase {
        id: String,
        #[serde(default)]
        parameters: Vec<Proposition>,
    },
    RecursorStep {
        id: String,
        argument: Proposition,
        proof: Box<Self>,
        #[serde(default)]
        parameters: Vec<Proposition>,
    },
    CoreLaw {
        id: String,
        args: Vec<Proposition>,
    },
    Block {
        steps: Vec<Self>,
        result: usize,
    },
    StepRef {
        index: usize,
    },
    ProgramRef {
        id: String,
    },
    Linear {
        conclusion: Proposition,
        terms: Vec<LinearTerm>,
    },
    Have {
        binder: String,
        statement: Proposition,
        proof: Box<Self>,
        body: Box<Self>,
    },
    Note {
        text: String,
        body: Box<Self>,
    },
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct LinearTerm {
    pub binder: String,
    pub coefficient: String,
}

impl Evidence {
    fn children(&self) -> [Option<&Self>; 3] {
        match self {
            Self::ImpliesIntro { body, .. } | Self::ForallIntro { body, .. } => {
                [Some(body), None, None]
            }
            Self::AndElimL { proof }
            | Self::AndElimR { proof }
            | Self::OrIntroL { proof, .. }
            | Self::OrIntroR { proof, .. }
            | Self::NotIntro { proof }
            | Self::ExFalso { proof, .. }
            | Self::Symm { proof }
            | Self::Congr { proof, .. }
            | Self::ForallElim { proof, .. }
            | Self::ExistsIntro { proof, .. }
            | Self::Least {
                nonempty: proof, ..
            }
            | Self::RecursorStep { proof, .. }
            | Self::Note { body: proof, .. } => [Some(proof), None, None],
            Self::Have { proof, body, .. } => [Some(proof), Some(body), None],
            Self::AndIntro { left, right }
            | Self::Trans { left, right }
            | Self::ImpliesElim {
                implication: left,
                premise: right,
            }
            | Self::NotElim {
                negation: left,
                premise: right,
            }
            | Self::ExistsElim {
                proof: left,
                body: right,
                ..
            }
            | Self::EqSubst {
                equality: left,
                proof: right,
                ..
            }
            | Self::Induction {
                base: left,
                step: right,
                ..
            } => [Some(left), Some(right), None],
            Self::OrElim {
                proof, left, right, ..
            } => [Some(proof), Some(left), Some(right)],
            _ => [None, None, None],
        }
    }

    fn lemma_dependencies<'a>(&'a self, dependencies: &mut Vec<&'a str>) -> Result<(), String> {
        match self {
            Self::TheoremRef { id } => dependencies.push(id),
            Self::Block { steps, result } => {
                for index in block_order(steps, *result)? {
                    steps[index].lemma_dependencies(dependencies)?;
                }
            }
            _ => {
                for child in self.children().into_iter().flatten() {
                    child.lemma_dependencies(dependencies)?;
                }
            }
        }
        Ok(())
    }

    fn step_dependencies(&self, deps: &mut Vec<usize>) {
        if let Self::StepRef { index } = self {
            deps.push(*index);
        }
        // Nested blocks have their own index space and no ordinary children.
        for child in self.children().into_iter().flatten() {
            child.step_dependencies(deps);
        }
    }
}

fn block_order(steps: &[Evidence], result: usize) -> Result<Vec<usize>, String> {
    if result >= steps.len() {
        return Err(format!("invalid block result {result}"));
    }
    let mut reachable = HashSet::new();
    let mut pending = vec![result];
    let mut dependencies = Vec::new();
    while let Some(index) = pending.pop() {
        if reachable.insert(index) {
            steps[index].step_dependencies(&mut dependencies);
            for previous in dependencies.drain(..) {
                if previous >= index {
                    return Err(format!(
                        "out-of-scope block step {previous} in step {index}"
                    ));
                }
                pending.push(previous);
            }
        }
    }
    let mut order: Vec<_> = reachable.into_iter().collect();
    order.sort_unstable();
    Ok(order)
}

/// A recursive step may call the function only at the predecessor argument.
///
/// The step is checked in the scope `[argument, value]`, so at depth zero the
/// predecessor is bound index 1. Nested binders shift that index by their own
/// depth. Any other recursive call would describe a definition that is not a
/// primitive recursion.
fn check_recursor_step(step: &Proposition, id: &str, fixed_count: usize) -> Result<(), String> {
    fn walk(term: &Proposition, depth: usize, id: &str, fixed_count: usize) -> Result<(), String> {
        use Proposition::*;
        match term {
            App { id: called, args } => {
                if called == id {
                    let expected = std::iter::once(depth + 1)
                        .chain((depth + 2..depth + 2 + fixed_count).rev())
                        .map(|index| Bound { index });
                    if args.iter().cloned().ne(expected) {
                        return Err(format!(
                            "recursor step calls {id:?} away from its predecessor"
                        ));
                    }
                }
                for arg in args {
                    walk(arg, depth, id, fixed_count)?;
                }
                Ok(())
            }
            Value { args, .. } => {
                for arg in args {
                    walk(arg, depth, id, fixed_count)?;
                }
                Ok(())
            }
            Bound { .. } | Symbol { .. } | Int { .. } | False => Ok(()),
            Add { left, right }
            | Sub { left, right }
            | Mul { left, right }
            | Div { left, right }
            | Eq { left, right }
            | Le { left, right }
            | Lt { left, right }
            | And { left, right }
            | Or { left, right }
            | Implies { left, right } => {
                walk(left, depth, id, fixed_count)?;
                walk(right, depth, id, fixed_count)
            }
            Neg { operand }
            | Not { operand }
            | Pow { base: operand, .. }
            | Len { seq: operand }
            | Sorted { seq: operand } => walk(operand, depth, id, fixed_count),
            Nth { seq, index } => {
                walk(seq, depth, id, fixed_count)?;
                walk(index, depth, id, fixed_count)
            }
            Forall { body, .. } | Exists { body, .. } => walk(body, depth + 1, id, fixed_count),
        }
    }
    walk(step, 0, id, fixed_count)
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Declaration {
    pub id: String,
    pub name: String,
    pub sort: Sort,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Bundle {
    format: String,
    theory: String,
    name: Option<String>,
    declarations: Vec<Declaration>,
    #[serde(default)]
    functions: Vec<Function>,
    #[serde(default)]
    programs: Vec<program::Program>,
    custom_axioms: Vec<CustomAxiom>,
    lemmas: Vec<Lemma>,
    #[serde(default)]
    annotations: Annotations,
    target: Proposition,
    proof: Evidence,
}

/// Authored prose carried with the evidence. It is never a checked fact.
#[derive(Clone, Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ContractClause {
    pub kind: String,
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
}

#[derive(Clone, Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Annotations {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub claim: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub strategy: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub contract: Vec<ContractClause>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CustomAxiom {
    id: String,
    statement: Proposition,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Lemma {
    id: String,
    statement: Proposition,
    proof: Evidence,
}

#[derive(Serialize)]
pub struct UsedAxiom {
    pub id: String,
    pub statement: Proposition,
    pub statement_text: String,
    pub path: Vec<String>,
}

#[derive(Serialize)]
pub struct Judgment {
    pub protocol_version: u32,
    pub status: &'static str,
    pub artifact_sha256: String,
    pub format: &'static str,
    pub theory: &'static str,
    pub unverified_author_label: Option<String>,
    pub declarations: Vec<Declaration>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub functions: Vec<Function>,
    pub statement: Proposition,
    pub statement_text: String,
    pub custom_axioms: Vec<UsedAxiom>,
}

#[derive(Serialize)]
pub struct Step {
    pub id: String,
    pub rule: &'static str,
    pub explanation: &'static str,
    pub context_id: usize,
    pub conclusion_sort: Sort,
    pub premises: Vec<String>,
    pub conclusion: Proposition,
    pub conclusion_text: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub binder: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reference_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub discharged: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub discharged_cases: Option<[String; 2]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub substitutions: Option<Vec<Proposition>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub context: Option<Proposition>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub binder_sort: Option<Sort>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub commentary: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub introduced_variable: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub introduced_hypothesis: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub provenance: Option<Provenance>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub law: Option<LawApplication>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub premise_conversion: Option<Conversion>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub conclusion_conversion: Option<Conversion>,
}

pub struct Verified {
    pub judgment: Judgment,
    pub steps: Vec<Step>,
    pub contexts: Vec<TraceContext>,
    pub annotations: Annotations,
}

type Declarations<'a> = HashMap<&'a str, &'a Declaration>;
#[derive(Default)]
struct Scope<'a> {
    hyps: Vec<(&'a str, Proposition, String, usize)>,
    binders: Vec<Sort>,
    variables: Vec<Variable>,
    blocks: Vec<BlockScope>,
}

struct BlockScope {
    depth: usize,
    entries: HashMap<usize, (Proposition, String)>,
}

pub const MAX_ARTIFACT_BYTES: usize = 8 * 1024 * 1024;
const MAX_STEPS: usize = 25_000;
const MAX_TRACE_WEIGHT: usize = 32 * 1024 * 1024;
const MAX_PROGRAMS: usize = 256;

fn program_order(programs: &[program::Program]) -> Result<Vec<&program::Program>, String> {
    let by_id: HashMap<&str, &program::Program> = programs
        .iter()
        .map(|program| (program.id.as_str(), program))
        .collect();
    let mut state: HashMap<&str, u8> = HashMap::new();
    let mut order = Vec::new();
    for program in programs {
        visit_program(program, &by_id, &mut state, &mut order)?;
    }
    Ok(order)
}

fn visit_program<'a>(
    program: &'a program::Program,
    by_id: &HashMap<&str, &'a program::Program>,
    state: &mut HashMap<&'a str, u8>,
    order: &mut Vec<&'a program::Program>,
) -> Result<(), String> {
    match state.get(program.id.as_str()) {
        Some(1) => {
            return Err(format!(
                "cyclic call dependency at program {:?}; recursive functions are not supported",
                program.id
            ));
        }
        Some(2) => return Ok(()),
        _ => {}
    }
    state.insert(program.id.as_str(), 1);
    for site in &program.calls {
        if site.callee == program.id {
            if program.measure.is_some() {
                continue;
            }
            return Err(format!(
                "program {:?} calls itself; recursive functions are not supported",
                program.id
            ));
        }
        let callee = by_id.get(site.callee.as_str()).ok_or_else(|| {
            format!(
                "program {:?} call {} names unknown callee program {:?}",
                program.id, site.id, site.callee
            )
        })?;
        visit_program(callee, by_id, state, order)?;
    }
    state.insert(program.id.as_str(), 2);
    order.push(program);
    Ok(())
}

pub fn verify(bytes: &[u8]) -> Result<Verified, String> {
    if bytes.len() > MAX_ARTIFACT_BYTES {
        return Err("proof file exceeds resource limit".into());
    }
    let source = std::str::from_utf8(bytes).map_err(|error| format!("invalid UTF-8: {error}"))?;
    let bundle: Bundle =
        serde_json::from_str(source).map_err(|error| format!("malformed proof file: {error}"))?;
    if bundle.format != FORMAT {
        return Err(format!("unsupported proof format {:?}", bundle.format));
    }
    if bundle.theory != THEORY {
        return Err(format!("unsupported theory {:?}", bundle.theory));
    }
    let mut ids = HashSet::new();
    let mut register = |id: &'_ str, kind| {
        if id.is_empty() {
            return Err(format!("empty {kind} ID"));
        }
        if law_formals(id).is_some() {
            return Err(format!("{kind} ID {id:?} is reserved by logos-core-v1"));
        }
        if !ids.insert(id.to_owned()) {
            return Err(format!("duplicate {kind} ID {id:?}"));
        }
        Ok(())
    };
    let mut declarations = HashMap::new();
    for declaration in &bundle.declarations {
        register(&declaration.id, "declaration")?;
        declarations.insert(declaration.id.as_str(), declaration);
    }
    let mut checker = Checker::new(declarations);
    // Transparent bodies and recursive steps mention earlier functions only,
    // so definition references are acyclic before any conversion takes place.
    // A recursor is the sole exception: its step may call itself at the
    // immediate predecessor, and the function stays opaque to conversion.
    for function in &bundle.functions {
        register(&function.id, "function")?;
        if function.body.is_some() && function.recursor.is_some() {
            return Err(format!(
                "function {:?} cannot have both a body and a recursor",
                function.id
            ));
        }
        if let Some(body) = &function.body {
            checker
                .sort(body, &function.params)?
                .expect(function.result)?;
        }
        if let Some(recursor) = &function.recursor {
            if function.params.first() != Some(&Sort::Int) || function.result != Sort::Int {
                return Err(format!(
                    "recursor {:?} must take a leading integer and return an integer",
                    function.id
                ));
            }
            // The base is evaluated before the function has any value. Only
            // the step may refer to the function, at its predecessor.
            let fixed = &function.params[1..];
            checker.sort(&recursor.base, fixed)?.expect(Sort::Int)?;
            checker.functions.insert(function.id.as_str(), function);
            let mut step_sorts = fixed.to_vec();
            step_sorts.extend([Sort::Int, Sort::Int]);
            checker
                .sort(&recursor.step, &step_sorts)?
                .expect(Sort::Int)?;
            check_recursor_step(&recursor.step, &function.id, fixed.len())?;
        }
        checker.functions.insert(function.id.as_str(), function);
    }
    let mut implemented = std::collections::HashSet::new();
    for program in &bundle.programs {
        register(&program.id, "program")?;
        if !implemented.insert(program.function.as_str()) {
            return Err(format!(
                "function {:?} has multiple executable bodies",
                program.function
            ));
        }
        checker.programs.insert(program.id.as_str(), program);
    }
    if bundle.programs.len() > MAX_PROGRAMS {
        return Err("proof file has too many programs".into());
    }
    for axiom in &bundle.custom_axioms {
        register(&axiom.id, "axiom")?;
        checker.check_proposition(&axiom.statement)?;
        checker.axioms.insert(axiom.id.as_str(), axiom);
    }
    let mut lemmas = HashMap::new();
    for lemma in &bundle.lemmas {
        register(&lemma.id, "lemma")?;
        checker.check_proposition(&lemma.statement)?;
        lemmas.insert(lemma.id.as_str(), lemma);
    }
    // Verify callees before callers. A call graph cycle is rejected here, so
    // no caller can ever use a contract that has not been independently
    // established by the same artifact.
    let order = program_order(&bundle.programs)?;
    for program in order {
        // A lemma may cite a previously verified program but cannot use
        // the current program's conclusion to discharge its own conditions.
        for obligation in &program.obligations {
            let mut dependencies = Vec::new();
            obligation.proof.lemma_dependencies(&mut dependencies)?;
            for id in dependencies {
                let lemma = lemmas
                    .get(id)
                    .ok_or_else(|| format!("unknown theorem reference {id:?}"))?;
                checker.check_lemmas(lemma, &lemmas)?;
            }
        }
        let path = format!("program:{}", program.id);
        let result = checker.verify_program(program, &path)?;
        checker.program_results.insert(program.id.clone(), result);
        checker
            .callee_info
            .insert(program.id.clone(), program.callee_info());
    }
    checker.check_proposition(&bundle.target)?;
    // Check only the lemmas reachable from the target proof, in dependency
    // order and with an empty local scope. Bundle-level format, ID and
    // namespace checks above already covered every supplied declaration.
    let mut dependencies = Vec::new();
    bundle.proof.lemma_dependencies(&mut dependencies)?;
    for id in dependencies {
        let lemma = lemmas
            .get(id)
            .ok_or_else(|| format!("unknown theorem reference {id:?}"))?;
        checker.check_lemmas(lemma, &lemmas)?;
    }
    checker.check_conclusion(&bundle.proof, &bundle.target, "proof")?;
    let statement = bundle.target;
    let statement_text = checker.render(&statement, false, false);
    let (custom_axioms, steps, contexts) = checker.target_trace();
    Ok(Verified {
        judgment: Judgment {
            protocol_version: PROTOCOL_VERSION,
            status: "verified",
            artifact_sha256: Sha256::digest(bytes)
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect(),
            format: FORMAT,
            theory: THEORY,
            unverified_author_label: bundle.name,
            declarations: bundle.declarations,
            functions: bundle.functions,
            statement,
            statement_text,
            custom_axioms,
        },
        steps,
        contexts,
        annotations: bundle.annotations,
    })
}

struct Checker<'a> {
    declarations: Declarations<'a>,
    functions: Functions<'a>,
    ambiguous_names: HashSet<&'a str>,
    steps: Vec<Step>,
    contexts: Vec<TraceContext>,
    context_ids: HashMap<(Vec<String>, Vec<String>), usize>,
    trace_weight: usize,
    axioms: HashMap<&'a str, &'a CustomAxiom>,
    checked_lemmas: HashMap<&'a str, &'a Lemma>,
    programs: HashMap<&'a str, &'a program::Program>,
    program_results: HashMap<String, (Proposition, Vec<String>)>,
    callee_info: HashMap<String, program::CalleeInfo>,
}

impl<'a> Checker<'a> {
    fn new(declarations: Declarations<'a>) -> Self {
        let mut names = HashSet::new();
        let ambiguous_names = declarations
            .values()
            .map(|declaration| declaration.name.as_str())
            .filter(|name| !names.insert(*name))
            .collect();
        Self {
            declarations,
            functions: HashMap::new(),
            ambiguous_names,
            steps: Vec::new(),
            contexts: Vec::new(),
            context_ids: HashMap::new(),
            trace_weight: 0,
            axioms: HashMap::new(),
            checked_lemmas: HashMap::new(),
            programs: HashMap::new(),
            program_results: HashMap::new(),
            callee_info: HashMap::new(),
        }
    }

    fn check_lemmas(
        &mut self,
        root: &'a Lemma,
        lemmas: &HashMap<&str, &'a Lemma>,
    ) -> Result<(), String> {
        // An explicit depth-first stack keeps lemma-chain length off the call stack.
        let mut visiting = HashSet::new();
        let mut pending = vec![(root, false)];
        let mut dependencies = Vec::new();
        while let Some((lemma, ready)) = pending.pop() {
            let id = lemma.id.as_str();
            if ready {
                self.check_conclusion(&lemma.proof, &lemma.statement, &lemma_path(id))?;
                self.checked_lemmas.insert(id, lemma);
                visiting.remove(id);
            } else if !self.checked_lemmas.contains_key(id) {
                if !visiting.insert(id) {
                    return Err(format!("cyclic theorem dependency at {id:?}"));
                }
                pending.push((lemma, true));
                lemma.proof.lemma_dependencies(&mut dependencies)?;
                for id in dependencies.drain(..).rev() {
                    let dependency = lemmas
                        .get(id)
                        .ok_or_else(|| format!("unknown theorem reference {id:?}"))?;
                    pending.push((dependency, false));
                }
            }
        }
        Ok(())
    }

    fn check_conclusion(
        &mut self,
        evidence: &'a Evidence,
        expected: &Proposition,
        path: &str,
    ) -> Result<Proposition, String> {
        let derived = self.infer(evidence, &mut Scope::default(), path)?;
        let conversion = self.compare(&derived, expected)?.ok_or_else(|| {
            let location = if path == "proof" {
                String::new()
            } else {
                format!("{path}: ")
            };
            format!(
                "{location}proof conclusion mismatch\nExpected: {}\nDerived:  {}",
                self.render(expected, false, false),
                self.render(&derived, false, false),
            )
        })?;
        if let Some(item) = &conversion {
            self.charge(&item.common_normal_form)?;
            self.charge(expected)?;
        }
        self.steps
            .last_mut()
            .expect("inference recorded a step")
            .conclusion_conversion = conversion;
        Ok(derived)
    }

    fn target_trace(self) -> (Vec<UsedAxiom>, Vec<Step>, Vec<TraceContext>) {
        let by_path: HashMap<_, _> = self
            .steps
            .iter()
            .map(|step| (step.id.as_str(), step))
            .collect();
        let mut parents: HashMap<&str, Option<&str>> = HashMap::from([("proof", None)]);
        let mut pending = vec!["proof"];
        let mut used_ids = HashSet::new();
        let mut used = Vec::new();
        while let Some(path) = pending.pop() {
            let step = by_path[path];
            if step.rule == "axiom_ref" {
                let id = step.reference_id.as_deref().expect("axiom ref has an ID");
                if used_ids.insert(id) {
                    let statement = &self.axioms[id].statement;
                    let mut chain = vec![path.to_owned()];
                    let mut current = path;
                    while let Some(parent) = parents[current] {
                        chain.push(parent.to_owned());
                        current = parent;
                    }
                    chain.reverse();
                    used.push(UsedAxiom {
                        id: id.to_owned(),
                        statement: statement.clone(),
                        statement_text: self.render(statement, false, true),
                        path: chain,
                    });
                }
            }
            // Markdown and the structured trace refer to discharged hypotheses,
            // including a `have` binder the body never uses. Those steps are
            // part of the argument even when no premise points at them.
            let mut links: Vec<&str> = step.premises.iter().map(String::as_str).collect();
            if let Some(id) = step.discharged.as_deref() {
                links.push(id);
            }
            if let Some([left, right]) = step.discharged_cases.as_ref() {
                links.extend([left.as_str(), right.as_str()]);
            }
            for premise in links.into_iter().rev() {
                if let std::collections::hash_map::Entry::Vacant(entry) = parents.entry(premise) {
                    entry.insert(Some(path));
                    pending.push(premise);
                }
            }
        }
        // Keep premise-first ordering while omitting unreachable lemmas.
        let reachable: Vec<_> = self
            .steps
            .iter()
            .map(|step| parents.contains_key(step.id.as_str()))
            .collect();
        let steps = self
            .steps
            .into_iter()
            .zip(reachable)
            .filter_map(|(step, reached)| reached.then_some(step))
            .collect();
        (used, steps, self.contexts)
    }

    fn verify_program(
        &mut self,
        program: &'a program::Program,
        path: &str,
    ) -> Result<(Proposition, Vec<String>), String> {
        use program::Statement;
        let function = *self
            .functions
            .get(program.function.as_str())
            .ok_or_else(|| format!("{path}: program {} names an unknown function", program.id))?;
        if function.body.is_some() || function.recursor.is_some() {
            return Err(format!(
                "{path}: program function {:?} must be opaque",
                program.function
            ));
        }
        let mut callees = self.callee_info.clone();
        if let Some(measure) = &program.measure {
            self.sort(measure, &[])?.expect(Sort::Int)?;
            callees.insert(program.id.clone(), program.callee_info());
        }
        let mut sorts = std::collections::BTreeMap::new();
        let mut seen = std::collections::HashSet::new();
        for id in program.variables() {
            if !seen.insert(id) {
                return Err(format!("{path}: duplicate program variable {id:?}"));
            }
            let declaration = self
                .declarations
                .get(id)
                .ok_or_else(|| format!("{path}: undeclared program variable {id:?}"))?;
            sorts.insert(id.to_owned(), declaration.sort);
        }
        if function.params.len() != program.params.len() {
            return Err(format!(
                "{path}: program {} has a different parameter count from its function",
                program.id
            ));
        }
        for (id, sort) in program.params.iter().zip(&function.params) {
            let actual = *sorts
                .get(id)
                .ok_or_else(|| format!("{path}: undeclared parameter {id:?}"))?;
            actual.expect(*sort)?;
        }
        if *sorts.get(&program.result).unwrap_or(&Sort::Int) != function.result {
            return Err(format!(
                "{path}: program result sort does not match its function"
            ));
        }
        self.check_proposition(&program.requires)?;
        self.check_proposition(&program.ensures)?;
        fn check_statements(
            checker: &Checker<'_>,
            program: &program::Program,
            callees: &HashMap<String, program::CalleeInfo>,
            path: &str,
            statements: &[Statement],
        ) -> Result<(), String> {
            for statement in statements {
                match statement {
                    Statement::Assign { name, value } => {
                        let sort = checker.sort(&Proposition::Symbol { id: name.clone() }, &[])?;
                        checker.sort(value, &[])?.expect(sort)?;
                    }
                    Statement::If {
                        condition,
                        then_body,
                        else_body,
                    } => {
                        checker.sort(condition, &[])?.expect(Sort::Prop)?;
                        check_statements(checker, program, callees, path, then_body)?;
                        check_statements(checker, program, callees, path, else_body)?;
                    }
                    Statement::While {
                        condition,
                        body,
                        invariant,
                        variant,
                        ..
                    } => {
                        checker.sort(condition, &[])?.expect(Sort::Prop)?;
                        checker.sort(invariant, &[])?.expect(Sort::Prop)?;
                        checker.sort(variant, &[])?.expect(Sort::Int)?;
                        check_statements(checker, program, callees, path, body)?;
                    }
                    Statement::Return { value } => {
                        let expected = checker.sort(
                            &Proposition::Symbol {
                                id: program.result.clone(),
                            },
                            &[],
                        )?;
                        checker.sort(value, &[])?.expect(expected)?;
                    }
                    Statement::Call { target, args, call } => {
                        let site = program
                            .calls
                            .iter()
                            .find(|site| site.id == *call)
                            .ok_or_else(|| format!("{path}: call {call:?} has no call site"))?;
                        let callee = callees.get(&site.callee).ok_or_else(|| {
                            format!("{path}: call {call:?} names an unverified callee")
                        })?;
                        let result = checker.sort(
                            &Proposition::Symbol {
                                id: callee.result.clone(),
                            },
                            &[],
                        )?;
                        checker
                            .sort(&Proposition::Symbol { id: target.clone() }, &[])?
                            .expect(result)?;
                        if args.len() != callee.params.len() {
                            return Err(format!(
                                "{path}: call {call:?} has the wrong number of arguments"
                            ));
                        }
                        for (index, argument) in args.iter().enumerate() {
                            let sort = checker.sort(argument, &[])?;
                            let expected = checker
                                .declarations
                                .get(callee.params[index].as_str())
                                .map(|declaration| declaration.sort)
                                .ok_or_else(|| format!("{path}: callee parameter is undeclared"))?;
                            if sort != expected {
                                return Err(format!(
                                    "{path}: argument {} of call {call:?} has sort {}, expected {}",
                                    index + 1,
                                    sort.name(),
                                    expected.name()
                                ));
                            }
                        }
                    }
                }
            }
            Ok(())
        }
        check_statements(self, program, &callees, path, &program.body)?;
        program::check_definite_assignment(program)?;
        program::check_clauses(program)?;
        program::check_calls(program, &callees)?;
        let variables = program.variables();
        let mut proofs: HashMap<&str, &Evidence> = HashMap::new();
        for obligation in &program.obligations {
            if proofs
                .insert(obligation.id.as_str(), &obligation.proof)
                .is_some()
            {
                return Err(format!(
                    "{path}: duplicate program obligation {:?}",
                    obligation.id
                ));
            }
        }
        let mut premises = Vec::new();
        for (id, raw) in program::conditions(program, &callees, &sorts)? {
            let goal = program::close(raw, &variables, &sorts);
            let proof = proofs
                .remove(id.as_str())
                .ok_or_else(|| format!("{path}: missing proof for program obligation {id:?}"))?;
            let obligation_path = format!("{path}.{id}");
            self.check_conclusion(proof, &goal, &obligation_path)?;
            premises.push(obligation_path);
        }
        if let Some((id, _)) = proofs.into_iter().next() {
            return Err(format!("{path}: unknown program obligation {id:?}"));
        }
        let target = program::contract(program, function, &sorts)?;
        Ok((target, premises))
    }

    fn check_proposition(&self, proposition: &Proposition) -> Result<(), String> {
        proposition.weight()?;
        let sort = self.sort(proposition, &[])?;
        sort.expect(Sort::Prop).map_err(|error| match proposition {
            Proposition::Symbol { id } => format!("declaration {id:?} {error}"),
            _ => error,
        })
    }

    fn check_recursor_parameters(
        &self,
        function: &Function,
        parameters: &[Proposition],
        binders: &[Sort],
    ) -> Result<(), String> {
        let expected = &function.params[1..];
        if parameters.len() != expected.len() {
            return Err(format!(
                "recursor {:?}: wrong number of fixed parameters",
                function.id
            ));
        }
        for (term, sort) in parameters.iter().zip(expected) {
            self.sort(term, binders)?.expect(*sort)?;
        }
        Ok(())
    }

    fn sort(&self, term: &Proposition, scope: &[Sort]) -> Result<Sort, String> {
        use Proposition::*;
        let child = |term| self.sort(term, scope);
        let require = |term, expected| {
            child(term)?.expect(expected).map_err(|error| match term {
                Symbol { id } => format!("declaration {id:?} {error}"),
                _ => error,
            })
        };
        match term {
            Symbol { id } => self
                .declarations
                .get(id.as_str())
                .map(|decl| decl.sort)
                .ok_or_else(|| format!("undeclared symbol {id:?}")),
            Bound { index } => scope
                .iter()
                .rev()
                .nth(*index)
                .copied()
                .ok_or_else(|| format!("out-of-scope bound variable {index}")),
            Int { value } => {
                integer(value)?;
                Ok(Sort::Int)
            }
            Add { left, right }
            | Sub { left, right }
            | Mul { left, right }
            | Div { left, right } => {
                require(left, Sort::Int)?;
                require(right, Sort::Int)?;
                Ok(Sort::Int)
            }
            Neg { operand } | Pow { base: operand, .. } => {
                require(operand, Sort::Int)?;
                Ok(Sort::Int)
            }
            Len { seq } => {
                require(seq, Sort::Seq)?;
                Ok(Sort::Int)
            }
            Nth { seq, index } => {
                require(seq, Sort::Seq)?;
                require(index, Sort::Int)?;
                Ok(Sort::Int)
            }
            Sorted { seq } => {
                require(seq, Sort::Seq)?;
                Ok(Sort::Prop)
            }
            Eq { left, right } => {
                require(right, child(left)?)?;
                Ok(Sort::Prop)
            }
            Le { left, right } => {
                require(left, Sort::Int)?;
                require(right, Sort::Int)?;
                Ok(Sort::Prop)
            }
            Lt { left, right } => {
                require(left, Sort::Int)?;
                require(right, Sort::Int)?;
                Ok(Sort::Prop)
            }
            False => Ok(Sort::Prop),
            Not { operand } => {
                require(operand, Sort::Prop)?;
                Ok(Sort::Prop)
            }
            And { left, right } | Or { left, right } | Implies { left, right } => {
                require(left, Sort::Prop)?;
                require(right, Sort::Prop)?;
                Ok(Sort::Prop)
            }
            Forall { sort, body, .. } | Exists { sort, body, .. } => {
                let mut nested = scope.to_vec();
                nested.push(*sort);
                self.sort(body, &nested)?.expect(Sort::Prop)?;
                Ok(Sort::Prop)
            }
            Value { op, args } => {
                if args.len() != op.signature().len() {
                    return Err(format!(
                        "wrong number of arguments for sequence operation {}",
                        op.name()
                    ));
                }
                for (arg, sort) in args.iter().zip(op.signature()) {
                    require(arg, *sort)?;
                }
                Ok(op.result())
            }
            App { id, args } => {
                let function = self
                    .functions
                    .get(id.as_str())
                    .ok_or_else(|| format!("undeclared function {id:?}"))?;
                if args.len() != function.params.len() {
                    return Err(format!("wrong number of arguments for function {id:?}"));
                }
                for (arg, sort) in args.iter().zip(&function.params) {
                    require(arg, *sort)?;
                }
                Ok(function.result)
            }
        }
    }

    // Outer None is a mismatch. Inner None denotes already identical syntax.
    fn compare(
        &self,
        left: &Proposition,
        right: &Proposition,
    ) -> Result<Option<Option<Conversion>>, String> {
        let common_normal_form = convert(left, &self.functions)?;
        if left != right && common_normal_form != convert(right, &self.functions)? {
            return Ok(None);
        }
        Ok(Some((left != right).then(|| Conversion {
            explanation: "The two expressions have the same normal form under the core conversion rules.",
            left: left.clone(),
            right: right.clone(),
            common_normal_form,
        })))
    }

    fn context_id(&mut self, scope: &Scope<'_>) -> usize {
        let variables = scope.variables.iter().map(|var| var.id.clone()).collect();
        let hypotheses = scope.hyps.iter().map(|(_, _, id, _)| id.clone()).collect();
        *self
            .context_ids
            .entry((variables, hypotheses))
            .or_insert_with(|| {
                let id = self.contexts.len();
                self.contexts.push(TraceContext {
                    id,
                    variables: scope.variables.clone(),
                    hypotheses: scope
                        .hyps
                        .iter()
                        .map(|(binder, _, id, depth)| LocalHypothesis {
                            id: id.clone(),
                            binder: (*binder).to_owned(),
                            binder_depth: *depth,
                        })
                        .collect(),
                });
                id
            })
    }

    fn equality(
        &self,
        p: Proposition,
        path: &str,
    ) -> Result<(Box<Proposition>, Box<Proposition>), String> {
        match p {
            Proposition::Eq { left, right } => Ok((left, right)),
            _ => match convert(&p, &self.functions)? {
                Proposition::Eq { left, right } => Ok((left, right)),
                _ => Err(format!("{path}: rule requires an equality premise")),
            },
        }
    }

    fn render(&self, proposition: &Proposition, nested: bool, typed: bool) -> String {
        self.render_scoped(proposition, nested, typed, &mut Vec::new())
    }

    fn render_scoped<'b>(
        &self,
        proposition: &'b Proposition,
        nested: bool,
        typed: bool,
        binders: &mut Vec<(&'b str, Sort)>,
    ) -> String {
        let (left, op, right) = match proposition {
            Proposition::Symbol { id } => {
                let name = self.declarations[id.as_str()].name.as_str();
                let label = if !name.is_empty()
                    && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                {
                    name.to_owned()
                } else {
                    format!("{name:?}")
                };
                return if typed {
                    format!(
                        "{label}[{id:?}]:{}",
                        self.declarations[id.as_str()].sort.name()
                    )
                } else if self.ambiguous_names.contains(name) {
                    format!("{label}[{id:?}]")
                } else {
                    label
                };
            }
            Proposition::Bound { index } => {
                return match binders.iter().rev().nth(*index) {
                    Some((name, sort)) if typed => format!("{name:?}[#{index}]:{}", sort.name()),
                    Some((name, _)) => name.to_string(),
                    None => format!("#{index}"),
                };
            }
            Proposition::Int { value } => return value.clone(),
            Proposition::False => return "⊥".into(),
            Proposition::Not { operand } => {
                return format!("¬{}", self.render_scoped(operand, true, typed, binders));
            }
            Proposition::Neg { operand } => {
                return format!("(−{})", self.render_scoped(operand, true, typed, binders));
            }
            Proposition::Pow { base, exponent } => {
                return format!(
                    "({}^{exponent})",
                    self.render_scoped(base, true, typed, binders)
                );
            }
            Proposition::Len { seq } => {
                return format!("len({})", self.render_scoped(seq, true, typed, binders));
            }
            Proposition::Nth { seq, index } => {
                return format!(
                    "{}[{}]",
                    self.render_scoped(seq, true, typed, binders),
                    self.render_scoped(index, false, typed, binders)
                );
            }
            Proposition::Sorted { seq } => {
                return format!("sorted({})", self.render_scoped(seq, true, typed, binders));
            }
            Proposition::Div { left, right } => {
                return format!(
                    "({} div {})",
                    self.render_scoped(left, true, typed, binders),
                    self.render_scoped(right, true, typed, binders)
                );
            }
            Proposition::Value { op, args } => {
                let args = args
                    .iter()
                    .map(|arg| self.render_scoped(arg, false, typed, binders))
                    .collect::<Vec<_>>()
                    .join(", ");
                return format!("{}({args})", op.name());
            }
            Proposition::App { id, args } => {
                let name = &self.functions[id.as_str()].name;
                let label = format!("{name:?}[{id:?}]");
                let args = args
                    .iter()
                    .map(|arg| self.render_scoped(arg, false, typed, binders))
                    .collect::<Vec<_>>()
                    .join(", ");
                return format!("{label}({args})");
            }
            Proposition::Forall { name, sort, body } | Proposition::Exists { name, sort, body } => {
                let quantifier = if matches!(proposition, Proposition::Exists { .. }) {
                    "∃"
                } else {
                    "∀"
                };
                let label = if !name.is_empty()
                    && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                {
                    name.clone()
                } else {
                    format!("{name:?}")
                };
                binders.push((name, *sort));
                let body = self.render_scoped(body, false, typed, binders);
                binders.pop();
                let text = format!("{quantifier}{label}:{}, {body}", sort.name());
                return if nested { format!("({text})") } else { text };
            }
            Proposition::Add { left, right } => (left, "+", right),
            Proposition::Sub { left, right } => (left, "−", right),
            Proposition::Mul { left, right } => (left, "·", right),
            Proposition::Eq { left, right } => (left, "=", right),
            Proposition::Le { left, right } => (left, "≤", right),
            Proposition::Lt { left, right } => (left, "<", right),
            Proposition::And { left, right } => (left, "∧", right),
            Proposition::Or { left, right } => (left, "∨", right),
            Proposition::Implies { left, right } => (left, "→", right),
        };
        let text = format!(
            "{} {op} {}",
            self.render_scoped(left, true, typed, binders),
            self.render_scoped(right, true, typed, binders)
        );
        if nested { format!("({text})") } else { text }
    }

    fn charge(&mut self, conclusion: &Proposition) -> Result<(), String> {
        self.trace_weight += conclusion.weight()?;
        if self.trace_weight > MAX_TRACE_WEIGHT {
            return Err("proof trace exceeds resource limit".into());
        }
        Ok(())
    }

    fn infer_under_hypothesis(
        &mut self,
        binder: &'a str,
        premise: &Proposition,
        body: &'a Evidence,
        scope: &mut Scope<'a>,
        (path, assumption, explanation): (&str, String, &'static str),
    ) -> Result<(String, Proposition), String> {
        self.charge(premise)?;
        if binder.is_empty() {
            return Err(format!("{path}: empty hypothesis binder"));
        }
        scope.hyps.push((
            binder,
            premise.clone(),
            assumption.clone(),
            scope.binders.len(),
        ));
        let context_id = self.context_id(scope);
        let mut variables = scope
            .variables
            .iter()
            .map(|var| (var.name.as_str(), var.sort))
            .collect();
        self.steps.push(Step {
            id: assumption.clone(),
            rule: "local_assumption",
            explanation,
            context_id,
            conclusion_sort: Sort::Prop,
            premises: Vec::new(),
            conclusion: premise.clone(),
            conclusion_text: self.render_scoped(premise, false, false, &mut variables),
            binder: Some(binder.to_owned()),
            discharged: None,
            discharged_cases: None,
            reference_id: None,
            substitutions: None,
            context: None,
            binder_sort: None,
            introduced_variable: None,
            introduced_hypothesis: Some(assumption.clone()),
            provenance: None,
            law: None,
            premise_conversion: None,
            conclusion_conversion: None,
            commentary: Vec::new(),
        });
        let result = self.infer(body, scope, path);
        scope.hyps.pop();
        Ok((assumption, result?))
    }

    fn nonnegative_here(&self, bound: &Proposition, shift: usize) -> Proposition {
        Proposition::Not {
            operand: Box::new(Proposition::Lt {
                left: Box::new(Proposition::Bound { index: 0 }),
                right: Box::new(bound.shift(shift)),
            }),
        }
    }

    fn check_rule_premise(
        &mut self,
        expected: &Proposition,
        actual: &Proposition,
        path: &str,
        message: &str,
    ) -> Result<Option<Conversion>, String> {
        let conversion = self
            .compare(expected, actual)?
            .ok_or_else(|| format!("{path}: {message}"))?;
        if let Some(item) = &conversion {
            self.charge(&item.left)?;
            self.charge(&item.right)?;
            self.charge(&item.common_normal_form)?;
        }
        Ok(conversion)
    }

    /// Open an existential: bind a fresh eigenvariable and assume its predicate.
    ///
    /// `premise` is the existential body, which already mentions the new
    /// innermost binder, so it is used unchanged as the local hypothesis.
    fn infer_under_eigenvariable(
        &mut self,
        name: &'a str,
        sort: Sort,
        binder: &'a str,
        premise: &Proposition,
        body: &'a Evidence,
        scope: &mut Scope<'a>,
        path: &str,
    ) -> Result<(String, String, Proposition), String> {
        if binder.is_empty() {
            return Err(format!("{path}: empty hypothesis binder"));
        }
        self.charge(premise)?;
        scope.binders.push(sort);
        let binding = Variable {
            id: format!("{path}.variable"),
            name: name.to_owned(),
            sort,
        };
        scope.variables.push(binding);
        let assumption = format!("{path}.assumption");
        scope.hyps.push((
            binder,
            premise.clone(),
            assumption.clone(),
            scope.binders.len(),
        ));
        let context_id = self.context_id(scope);
        let mut variables = scope
            .variables
            .iter()
            .map(|var| (var.name.as_str(), var.sort))
            .collect();
        self.steps.push(Step {
            id: assumption.clone(),
            rule: "local_assumption",
            explanation: "Assume the predicate of the existential for a fresh witness.",
            context_id,
            conclusion_sort: Sort::Prop,
            premises: Vec::new(),
            conclusion: premise.clone(),
            conclusion_text: self.render_scoped(premise, false, false, &mut variables),
            binder: Some(binder.to_owned()),
            discharged: None,
            discharged_cases: None,
            reference_id: None,
            substitutions: None,
            context: None,
            binder_sort: None,
            introduced_variable: None,
            introduced_hypothesis: Some(assumption.clone()),
            provenance: None,
            law: None,
            premise_conversion: None,
            conclusion_conversion: None,
            commentary: Vec::new(),
        });
        let result = self.infer(body, scope, path);
        scope.hyps.pop();
        scope.variables.pop();
        scope.binders.pop();
        Ok((format!("{path}.variable"), assumption, result?))
    }

    fn infer(
        &mut self,
        evidence: &'a Evidence,
        scope: &mut Scope<'a>,
        path: &str,
    ) -> Result<Proposition, String> {
        if let Evidence::Note { text, body } = evidence {
            if text.trim().is_empty() {
                return Err(format!("{path}: note text is empty"));
            }
            let conclusion = self.infer(body, scope, path)?;
            let step = self
                .steps
                .last_mut()
                .ok_or_else(|| format!("{path}: note has no checked step to follow"))?;
            step.commentary.push(text.clone());
            return Ok(conclusion);
        }
        if self.steps.len() >= MAX_STEPS {
            return Err("proof steps exceed resource limit".into());
        }
        let mut reference_id = None;
        let mut substitutions = None;
        let mut context = None;
        let mut binder_sort = None;
        let mut introduced_variable = None;
        let mut introduced_hypothesis = None;
        let mut discharged_cases = None;
        let mut provenance = None;
        let mut law = None;
        let mut premise_conversion = None;
        let (rule, premises, conclusion, binder, discharged) = match evidence {
            Evidence::Note { .. } => unreachable!("note handled before inference"),
            Evidence::ImpliesIntro {
                binder,
                premise,
                body,
            } => {
                self.sort(premise, &scope.binders)?.expect(Sort::Prop)?;
                let body_path = format!("{path}.body");
                let (assumption, result) = self.infer_under_hypothesis(
                    binder,
                    premise,
                    body,
                    scope,
                    (
                        &body_path,
                        format!("{path}.assumption"),
                        rule_explanation("local_assumption", None),
                    ),
                )?;
                introduced_hypothesis = Some(assumption.clone());
                let conclusion = Proposition::Implies {
                    left: Box::new(premise.clone()),
                    right: Box::new(result),
                };
                (
                    "implies_intro",
                    vec![assumption.clone(), body_path],
                    conclusion,
                    Some(binder.clone()),
                    Some(assumption),
                )
            }
            Evidence::ImpliesElim {
                implication,
                premise,
            } => {
                let impl_path = format!("{path}.implication");
                let premise_path = format!("{path}.premise");
                let inferred = self.infer(implication, scope, &impl_path)?;
                let implication = if matches!(inferred, Proposition::Implies { .. }) {
                    inferred
                } else {
                    convert(&inferred, &self.functions)?
                };
                let Proposition::Implies { left, right } = implication else {
                    return Err(format!("{path}: implies_elim requires an implication"));
                };
                let premise = self.infer(premise, scope, &premise_path)?;
                premise_conversion = self.compare(&left, &premise)?.ok_or_else(|| {
                    format!("{path}: implication antecedent does not match premise")
                })?;
                (
                    "implies_elim",
                    vec![impl_path, premise_path],
                    *right,
                    None,
                    None,
                )
            }
            Evidence::OrIntroL { proof, other } | Evidence::OrIntroR { proof, other } => {
                self.sort(other, &scope.binders)?.expect(Sort::Prop)?;
                self.charge(other)?;
                let proof_path = format!("{path}.proof");
                let known = Box::new(self.infer(proof, scope, &proof_path)?);
                let other = Box::new(other.clone());
                let (rule, left, right) = if matches!(evidence, Evidence::OrIntroL { .. }) {
                    ("or_intro_l", known, other)
                } else {
                    ("or_intro_r", other, known)
                };
                (
                    rule,
                    vec![proof_path],
                    Proposition::Or { left, right },
                    None,
                    None,
                )
            }
            Evidence::OrElim {
                proof,
                binder,
                left,
                right,
            } => {
                let proof_path = format!("{path}.proof");
                let inferred = self.infer(proof, scope, &proof_path)?;
                let disjunction = if matches!(inferred, Proposition::Or { .. }) {
                    inferred
                } else {
                    convert(&inferred, &self.functions)?
                };
                let Proposition::Or { left: a, right: b } = disjunction else {
                    return Err(format!("{path}: or_elim requires a disjunction"));
                };
                let left_path = format!("{path}.left");
                // A branch implication can have an assumption of its own.
                let (left_assumption, left_result) = self.infer_under_hypothesis(
                    binder,
                    &a,
                    left,
                    scope,
                    (
                        &left_path,
                        format!("{path}.left_assumption"),
                        "Assume the left disjunct for the first case.",
                    ),
                )?;
                let right_path = format!("{path}.right");
                let (right_assumption, right_result) = self.infer_under_hypothesis(
                    binder,
                    &b,
                    right,
                    scope,
                    (
                        &right_path,
                        format!("{path}.right_assumption"),
                        "Assume the right disjunct for the second case.",
                    ),
                )?;
                premise_conversion = self
                    .compare(&left_result, &right_result)?
                    .ok_or_else(|| format!("{path}: case branches prove different conclusions"))?;
                discharged_cases = Some([left_assumption.clone(), right_assumption.clone()]);
                (
                    "or_elim",
                    vec![
                        proof_path,
                        left_assumption,
                        left_path,
                        right_assumption,
                        right_path,
                    ],
                    left_result,
                    Some(binder.clone()),
                    None,
                )
            }
            Evidence::NotIntro { proof } => {
                let proof_path = format!("{path}.proof");
                let inferred = self.infer(proof, scope, &proof_path)?;
                let implication = if matches!(inferred, Proposition::Implies { .. }) {
                    inferred
                } else {
                    convert(&inferred, &self.functions)?
                };
                let Proposition::Implies { left, right } = implication else {
                    return Err(format!(
                        "{path}: not_intro requires an implication to falsehood"
                    ));
                };
                premise_conversion =
                    self.compare(&right, &Proposition::False)?.ok_or_else(|| {
                        format!("{path}: not_intro requires an implication to falsehood")
                    })?;
                (
                    "not_intro",
                    vec![proof_path],
                    Proposition::Not { operand: left },
                    None,
                    None,
                )
            }
            Evidence::NotElim { negation, premise } => {
                let neg_path = format!("{path}.negation");
                let premise_path = format!("{path}.premise");
                let inferred = self.infer(negation, scope, &neg_path)?;
                let negation = if matches!(inferred, Proposition::Not { .. }) {
                    inferred
                } else {
                    convert(&inferred, &self.functions)?
                };
                let Proposition::Not { operand } = negation else {
                    return Err(format!("{path}: not_elim requires a negation"));
                };
                let premise = self.infer(premise, scope, &premise_path)?;
                premise_conversion = self
                    .compare(&operand, &premise)?
                    .ok_or_else(|| format!("{path}: negation operand does not match premise"))?;
                (
                    "not_elim",
                    vec![neg_path, premise_path],
                    Proposition::False,
                    None,
                    None,
                )
            }
            Evidence::ExFalso { proof, conclusion } => {
                self.sort(conclusion, &scope.binders)?.expect(Sort::Prop)?;
                self.charge(conclusion)?;
                let proof_path = format!("{path}.proof");
                let premise = self.infer(proof, scope, &proof_path)?;
                premise_conversion = self
                    .compare(&premise, &Proposition::False)?
                    .ok_or_else(|| format!("{path}: ex_falso requires a proof of falsehood"))?;
                ("ex_falso", vec![proof_path], conclusion.clone(), None, None)
            }
            Evidence::HypRef { binder } => {
                let (_, proposition, assumption, depth) = scope
                    .hyps
                    .iter()
                    .rev()
                    .find(|(name, _, _, _)| *name == binder)
                    .ok_or_else(|| format!("{path}: out-of-scope hypothesis {binder:?}"))?;
                provenance = Some(Provenance {
                    kind: "local_hypothesis",
                    id: assumption.clone(),
                    proof_step: Some(assumption.clone()),
                });
                (
                    "hyp_ref",
                    vec![assumption.clone()],
                    proposition.shift(scope.binders.len() - depth),
                    Some(binder.clone()),
                    None,
                )
            }
            Evidence::AxiomRef { id } => {
                let axiom = self
                    .axioms
                    .get(id.as_str())
                    .ok_or_else(|| format!("{path}: unknown axiom reference {id:?}"))?;
                reference_id = Some(id.clone());
                provenance = Some(Provenance {
                    kind: "custom_axiom",
                    id: id.clone(),
                    proof_step: None,
                });
                ("axiom_ref", Vec::new(), axiom.statement.clone(), None, None)
            }
            Evidence::TheoremRef { id } => {
                let lemma = self
                    .checked_lemmas
                    .get(id.as_str())
                    .ok_or_else(|| format!("{path}: unknown theorem reference {id:?}"))?;
                reference_id = Some(id.clone());
                provenance = Some(Provenance {
                    kind: "checked_lemma",
                    id: id.clone(),
                    proof_step: Some(lemma_path(id)),
                });
                (
                    "theorem_ref",
                    vec![lemma_path(id)],
                    lemma.statement.clone(),
                    None,
                    None,
                )
            }
            Evidence::ForallIntro { name, sort, body } => {
                // Extending the index scope introduces a fresh variable. Existing
                // hypotheses are lifted on lookup, so they cannot mention it.
                scope.binders.push(*sort);
                let binding = Variable {
                    id: format!("{path}.variable"),
                    name: name.clone(),
                    sort: *sort,
                };
                introduced_variable = Some(binding.id.clone());
                scope.variables.push(binding);
                let body_path = format!("{path}.body");
                let result = self.infer(body, scope, &body_path);
                scope.binders.pop();
                scope.variables.pop();
                binder_sort = Some(*sort);
                let conclusion = Proposition::Forall {
                    name: name.clone(),
                    sort: *sort,
                    body: Box::new(result?),
                };
                (
                    "forall_intro",
                    vec![body_path],
                    conclusion,
                    Some(name.clone()),
                    None,
                )
            }
            Evidence::ForallElim { proof, term } => {
                let proof_path = format!("{path}.proof");
                let inferred = self.infer(proof, scope, &proof_path)?;
                let universal = if matches!(inferred, Proposition::Forall { .. }) {
                    inferred
                } else {
                    convert(&inferred, &self.functions)?
                };
                let Proposition::Forall { sort, body, .. } = universal else {
                    return Err(format!("{path}: forall_elim requires a universal premise"));
                };
                self.sort(term, &scope.binders)?.expect(sort)?;
                substitutions = Some(vec![term.clone()]);
                let conclusion = instantiate_bounded(&body, std::slice::from_ref(term))?;
                ("forall_elim", vec![proof_path], conclusion, None, None)
            }
            Evidence::ExistsIntro {
                goal,
                witness,
                proof,
            } => {
                let Proposition::Exists { name, sort, body } = goal else {
                    return Err(format!("{path}: exists_intro requires an existential goal"));
                };
                self.sort(goal, &scope.binders)
                    .map_err(|error| format!("{path}: existential goal {error}"))?;
                self.sort(witness, &scope.binders)
                    .and_then(|actual| actual.expect(*sort))
                    .map_err(|error| format!("{path}: existential witness {error}"))?;

                // The existential binder scopes only over its predicate. Both the
                // witness and its evidence use the surrounding proof scope.
                let expected = instantiate_bounded(body, std::slice::from_ref(witness))?;
                let proof_path = format!("{path}.proof");
                let actual = self.infer(proof, scope, &proof_path)?;
                premise_conversion = self.compare(&expected, &actual)?.ok_or_else(|| {
                    format!(
                        "{path}: proof does not establish the instantiated existential predicate"
                    )
                })?;
                self.charge(witness)?;
                substitutions = Some(vec![witness.clone()]);
                binder_sort = Some(*sort);
                (
                    "exists_intro",
                    vec![proof_path],
                    goal.clone(),
                    Some(name.clone()),
                    None,
                )
            }
            Evidence::ExistsElim {
                proof,
                name,
                binder,
                body,
            } => {
                let proof_path = format!("{path}.proof");
                let inferred = self.infer(proof, scope, &proof_path)?;
                let exists = if matches!(inferred, Proposition::Exists { .. }) {
                    inferred
                } else {
                    convert(&inferred, &self.functions)?
                };
                let Proposition::Exists {
                    sort,
                    body: predicate,
                    ..
                } = exists
                else {
                    return Err(format!(
                        "{path}: exists_elim requires an existential premise"
                    ));
                };
                if !matches!(sort, Sort::Int | Sort::Seq) {
                    return Err(format!(
                        "{path}: exists_elim requires an integer or sequence binder"
                    ));
                }
                let body_path = format!("{path}.body");
                let (_variable, assumption, result) = self.infer_under_eigenvariable(
                    name, sort, binder, &predicate, body, scope, &body_path,
                )?;
                binder_sort = Some(sort);
                let conclusion = result
                    .lower_outer()
                    .map_err(|error| format!("{path}: {error}"))?;
                (
                    "exists_elim",
                    vec![proof_path, assumption.clone(), body_path],
                    conclusion,
                    Some(name.clone()),
                    Some(assumption),
                )
            }
            Evidence::EqSubst {
                equality,
                context: template,
                proof,
            } => {
                let equality_path = format!("{path}.equality");
                let proof_path = format!("{path}.proof");
                let inferred = self.infer(equality, scope, &equality_path)?;
                let (left, right) = self.equality(inferred, path)?;
                let sort = self.sort(&left, &scope.binders)?;
                scope.binders.push(sort);
                let template_sort = self.sort(template, &scope.binders);
                scope.binders.pop();
                template_sort?.expect(Sort::Prop)?;
                binder_sort = Some(sort);
                let expected = instantiate_bounded(template, std::slice::from_ref(&*left))?;
                let premise = self.infer(proof, scope, &proof_path)?;
                premise_conversion = self.compare(&expected, &premise)?.ok_or_else(|| {
                    format!("{path}: eq_subst premise does not establish P(left)")
                })?;
                let conclusion = instantiate_bounded(template, std::slice::from_ref(&*right))?;
                context = Some(template.clone());
                (
                    "eq_subst",
                    vec![equality_path, proof_path],
                    conclusion,
                    None,
                    None,
                )
            }
            Evidence::Induction {
                bound,
                name,
                predicate,
                base,
                step,
            } => {
                self.sort(bound, &scope.binders)?.expect(Sort::Int)?;
                scope.binders.push(Sort::Int);
                let predicate_sort = self.sort(predicate, &scope.binders);
                scope.binders.pop();
                predicate_sort?.expect(Sort::Prop)?;

                let base_path = format!("{path}.base");
                let base_expected = instantiate_predicate(predicate, 0, bound);
                let base_actual = self.infer(base, scope, &base_path)?;
                self.check_rule_premise(
                    &base_expected,
                    &base_actual,
                    &base_path,
                    "induction base does not establish P(bound)",
                )?;

                let variable = Proposition::Bound { index: 0 };
                let successor = Proposition::Add {
                    left: Box::new(variable.clone()),
                    right: Box::new(Proposition::Int { value: "1".into() }),
                };
                let p_variable = instantiate_predicate(predicate, 1, &variable);
                let p_successor = instantiate_predicate(predicate, 1, &successor);
                let step_expected = Proposition::Forall {
                    name: name.clone(),
                    sort: Sort::Int,
                    body: Box::new(Proposition::Implies {
                        left: Box::new(self.nonnegative_here(bound, 1)),
                        right: Box::new(Proposition::Implies {
                            left: Box::new(p_variable.clone()),
                            right: Box::new(p_successor),
                        }),
                    }),
                };
                let step_path = format!("{path}.step");
                let step_actual = self.infer(step, scope, &step_path)?;
                premise_conversion = self.check_rule_premise(
                    &step_expected,
                    &step_actual,
                    &step_path,
                    "induction step does not establish P(k) -> P(k + 1)",
                )?;

                binder_sort = Some(Sort::Int);
                let conclusion = Proposition::Forall {
                    name: name.clone(),
                    sort: Sort::Int,
                    body: Box::new(Proposition::Implies {
                        left: Box::new(self.nonnegative_here(bound, 1)),
                        right: Box::new(p_variable),
                    }),
                };
                (
                    "induction",
                    vec![base_path, step_path],
                    conclusion,
                    Some(name.clone()),
                    None,
                )
            }
            Evidence::Least {
                bound,
                name,
                predicate,
                nonempty,
            } => {
                self.sort(bound, &scope.binders)?.expect(Sort::Int)?;
                scope.binders.push(Sort::Int);
                let predicate_sort = self.sort(predicate, &scope.binders);
                scope.binders.pop();
                predicate_sort?.expect(Sort::Prop)?;

                let witness = Proposition::Bound { index: 0 };
                let p_witness = instantiate_predicate(predicate, 1, &witness);
                let membership = Proposition::And {
                    left: Box::new(self.nonnegative_here(bound, 1)),
                    right: Box::new(p_witness),
                };
                let nonempty_expected = Proposition::Exists {
                    name: name.clone(),
                    sort: Sort::Int,
                    body: Box::new(membership.clone()),
                };
                let nonempty_path = format!("{path}.nonempty");
                let nonempty_actual = self.infer(nonempty, scope, &nonempty_path)?;
                premise_conversion = self.check_rule_premise(
                    &nonempty_expected,
                    &nonempty_actual,
                    &nonempty_path,
                    "least element requires a nonempty witness",
                )?;

                let smallest = Proposition::Bound { index: 0 };
                let candidate = Proposition::Bound { index: 1 };
                let p_smallest = instantiate_predicate(predicate, 2, &smallest);
                let minimal = Proposition::Forall {
                    name: name.clone(),
                    sort: Sort::Int,
                    body: Box::new(Proposition::Implies {
                        left: Box::new(Proposition::And {
                            left: Box::new(self.nonnegative_here(bound, 2)),
                            right: Box::new(Proposition::Lt {
                                left: Box::new(smallest),
                                right: Box::new(candidate),
                            }),
                        }),
                        right: Box::new(Proposition::Not {
                            operand: Box::new(p_smallest),
                        }),
                    }),
                };
                let conclusion = Proposition::Exists {
                    name: name.clone(),
                    sort: Sort::Int,
                    body: Box::new(Proposition::And {
                        left: Box::new(membership),
                        right: Box::new(minimal),
                    }),
                };
                binder_sort = Some(Sort::Int);
                (
                    "least",
                    vec![nonempty_path],
                    conclusion,
                    Some(name.clone()),
                    None,
                )
            }
            Evidence::RecursorBase { id, parameters } => {
                let function = self
                    .functions
                    .get(id.as_str())
                    .ok_or_else(|| format!("{path}: unknown function {id:?}"))?;
                let recursor = function.recursor.as_ref().ok_or_else(|| {
                    format!("{path}: function {id:?} is not a recursive definition")
                })?;
                self.check_recursor_parameters(function, parameters, &scope.binders)?;
                let bindings = parameters.iter().rev().cloned().collect::<Vec<_>>();
                let base = instantiate_bounded(&recursor.base, &bindings)?;
                let mut arguments = vec![Proposition::Int { value: "0".into() }];
                arguments.extend_from_slice(parameters);
                reference_id = Some(id.clone());
                let conclusion = Proposition::Eq {
                    left: Box::new(Proposition::App {
                        id: id.clone(),
                        args: arguments,
                    }),
                    right: Box::new(base),
                };
                ("recursor_base", Vec::new(), conclusion, None, None)
            }
            Evidence::RecursorStep {
                id,
                argument,
                proof,
                parameters,
            } => {
                let step_expression = {
                    let function = self
                        .functions
                        .get(id.as_str())
                        .ok_or_else(|| format!("{path}: unknown function {id:?}"))?;
                    let recursor = function.recursor.as_ref().ok_or_else(|| {
                        format!("{path}: function {id:?} is not a recursive definition")
                    })?;
                    self.check_recursor_parameters(function, parameters, &scope.binders)?;
                    recursor.step.clone()
                };
                self.sort(argument, &scope.binders)?.expect(Sort::Int)?;
                let nonnegative = Proposition::Not {
                    operand: Box::new(Proposition::Lt {
                        left: Box::new(argument.clone()),
                        right: Box::new(Proposition::Int { value: "0".into() }),
                    }),
                };
                let proof_path = format!("{path}.proof");
                let premise = self.infer(proof, scope, &proof_path)?;
                premise_conversion = self.check_rule_premise(
                    &nonnegative,
                    &premise,
                    &proof_path,
                    "recursor step requires a nonnegative argument",
                )?;
                let mut arguments = vec![argument.clone()];
                arguments.extend_from_slice(parameters);
                let value = Proposition::App {
                    id: id.clone(),
                    args: arguments.clone(),
                };
                let mut bindings = vec![value, argument.clone()];
                bindings.extend(parameters.iter().rev().cloned());
                let step_term = instantiate_bounded(&step_expression, &bindings)?;
                let successor = Proposition::Add {
                    left: Box::new(argument.clone()),
                    right: Box::new(Proposition::Int { value: "1".into() }),
                };
                arguments[0] = successor;
                let conclusion = Proposition::Eq {
                    left: Box::new(Proposition::App {
                        id: id.clone(),
                        args: arguments,
                    }),
                    right: Box::new(step_term),
                };
                reference_id = Some(id.clone());
                ("recursor_step", vec![proof_path], conclusion, None, None)
            }
            Evidence::Refl { term } => {
                self.sort(term, &scope.binders)?;
                let conclusion = Proposition::Eq {
                    left: Box::new(term.clone()),
                    right: Box::new(term.clone()),
                };
                ("refl", Vec::new(), conclusion, None, None)
            }
            Evidence::Symm { proof } => {
                let proof_path = format!("{path}.proof");
                let inferred = self.infer(proof, scope, &proof_path)?;
                let (right, left) = self.equality(inferred, path)?;
                (
                    "symm",
                    vec![proof_path],
                    Proposition::Eq { left, right },
                    None,
                    None,
                )
            }
            Evidence::Trans { left, right } => {
                let left_path = format!("{path}.left");
                let right_path = format!("{path}.right");
                let lhs = self.infer(left, scope, &left_path)?;
                let rhs = self.infer(right, scope, &right_path)?;
                let (left, middle_left) = self.equality(lhs, path)?;
                let (middle_right, right) = self.equality(rhs, path)?;
                premise_conversion = self
                    .compare(&middle_left, &middle_right)?
                    .ok_or_else(|| format!("{path}: transitivity middle terms do not match"))?;
                (
                    "trans",
                    vec![left_path, right_path],
                    Proposition::Eq { left, right },
                    None,
                    None,
                )
            }
            Evidence::Congr {
                context: template,
                proof,
            } => {
                let proof_path = format!("{path}.proof");
                let inferred = self.infer(proof, scope, &proof_path)?;
                let (left, right) = self.equality(inferred, path)?;
                let sort = self.sort(&left, &scope.binders)?;
                scope.binders.push(sort);
                let result = self.sort(template, &scope.binders);
                scope.binders.pop();
                result?;
                context = Some(template.clone());
                binder_sort = Some(sort);
                let apply = |arg| instantiate_bounded(template, &[arg]).map(Box::new);
                let conclusion = Proposition::Eq {
                    left: apply(*left)?,
                    right: apply(*right)?,
                };
                ("congr", vec![proof_path], conclusion, None, None)
            }
            Evidence::CoreLaw { id, args } => {
                let formals =
                    law_formals(id).ok_or_else(|| format!("{path}: unknown core law {id:?}"))?;
                if args.len() != formals.len() {
                    return Err(format!(
                        "{path}: core law {id:?} requires {} substitutions",
                        formals.len()
                    ));
                }
                let expected = law_arg_sorts(id);
                for (arg, sort) in args.iter().zip(&expected) {
                    self.sort(arg, &scope.binders)?.expect(*sort)?;
                }
                reference_id = Some(id.clone());
                substitutions = Some(args.clone());
                provenance = Some(Provenance {
                    kind: "core_law",
                    id: id.clone(),
                    proof_step: None,
                });
                let formal_args: Vec<_> = formals
                    .iter()
                    .map(|name| Proposition::Symbol { id: (*name).into() })
                    .collect();
                let sorts = law_arg_sorts(id);
                law = Some(LawApplication {
                    id: id.clone(),
                    formal_statement: instantiate_law(id, &formal_args)
                        .expect("checked law and arity"),
                    substitution: formals
                        .iter()
                        .zip(args)
                        .zip(sorts)
                        .map(|((formal, actual), sort)| Substitution {
                            formal,
                            actual: actual.clone(),
                            sort,
                        })
                        .collect(),
                });
                let conclusion = instantiate_law(id, args).expect("checked law and arity");
                ("core_law", Vec::new(), conclusion, None, None)
            }
            Evidence::Block { steps, result } => {
                scope.blocks.push(BlockScope {
                    depth: scope.binders.len(),
                    entries: HashMap::new(),
                });
                for index in block_order(steps, *result)? {
                    let step_path = format!("{path}.steps[{index}]");
                    let conclusion = self.infer(&steps[index], scope, &step_path)?;
                    scope
                        .blocks
                        .last_mut()
                        .unwrap()
                        .entries
                        .insert(index, (conclusion, step_path));
                }
                let mut block = scope.blocks.pop().unwrap();
                let (conclusion, result_path) =
                    block.entries.remove(result).expect("result step checked");
                ("block", vec![result_path], conclusion, None, None)
            }
            Evidence::StepRef { index } => {
                let block = scope
                    .blocks
                    .last()
                    .ok_or_else(|| format!("{path}: out-of-scope block step"))?;
                let (statement, step_path) = block
                    .entries
                    .get(index)
                    .ok_or_else(|| format!("{path}: out-of-scope block step {index}"))?;
                (
                    "step_ref",
                    vec![step_path.clone()],
                    statement.shift(scope.binders.len() - block.depth),
                    None,
                    None,
                )
            }
            Evidence::Linear { conclusion, terms } => {
                self.sort(conclusion, &scope.binders)?.expect(Sort::Prop)?;
                let mut hypotheses = Vec::new();
                let mut premises = Vec::new();
                for (binder, proposition, _assumption, depth) in &scope.hyps {
                    let shifted = proposition.shift(scope.binders.len() - depth);
                    hypotheses.push(((*binder).to_owned(), shifted));
                }
                let mut parsed = Vec::new();
                for term in terms {
                    let coefficient = linear::Rational::parse(&term.coefficient)
                        .map_err(|error| format!("{path}: {error}"))?;
                    if !premises.contains(&term.binder) {
                        let (_, _, assumption, _) = scope
                            .hyps
                            .iter()
                            .rev()
                            .find(|(binder, _, _, _)| *binder == term.binder)
                            .ok_or_else(|| {
                                format!("{path}: linear: unknown hypothesis {:?}", term.binder)
                            })?;
                        premises.push(assumption.clone());
                    }
                    parsed.push((term.binder.clone(), coefficient));
                }
                linear::verify(conclusion, &parsed, &hypotheses)
                    .map_err(|error| format!("{path}: {error}"))?;
                ("linear", premises, conclusion.clone(), None, None)
            }
            Evidence::Have {
                binder,
                statement,
                proof,
                body,
            } => {
                self.sort(statement, &scope.binders)?.expect(Sort::Prop)?;
                if binder.is_empty() {
                    return Err(format!("{path}: empty have binder"));
                }
                let proof_path = format!("{path}.proof");
                let actual = self.infer(proof, scope, &proof_path)?;
                premise_conversion = self.compare(statement, &actual)?.ok_or_else(|| {
                    format!("{path}: have proof does not establish the stated fact")
                })?;
                let body_path = format!("{path}.body");
                let (assumption, result) = self.infer_under_hypothesis(
                    binder,
                    statement,
                    body,
                    scope,
                    (
                        &body_path,
                        format!("{path}.assumption"),
                        "Use the checked intermediate conclusion as a local hypothesis.",
                    ),
                )?;
                (
                    "have",
                    vec![proof_path, body_path],
                    result,
                    Some(binder.clone()),
                    Some(assumption),
                )
            }
            Evidence::ProgramRef { id } => {
                let (target, obligations) =
                    self.program_results.get(id).cloned().ok_or_else(|| {
                        format!("{path}: unknown or unverified program reference {id:?}")
                    })?;
                ("program_ref", obligations, target, None, None)
            }
            Evidence::AndIntro { left, right } => {
                let left_path = format!("{path}.left");
                let right_path = format!("{path}.right");
                let left = self.infer(left, scope, &left_path)?;
                let right = self.infer(right, scope, &right_path)?;
                (
                    "and_intro",
                    vec![left_path, right_path],
                    Proposition::And {
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    None,
                    None,
                )
            }
            Evidence::AndElimL { proof } | Evidence::AndElimR { proof } => {
                let proof_path = format!("{path}.proof");
                let left_rule = matches!(evidence, Evidence::AndElimL { .. });
                let rule = if left_rule {
                    "and_elim_l"
                } else {
                    "and_elim_r"
                };
                let inferred = self.infer(proof, scope, &proof_path)?;
                let premise = if matches!(inferred, Proposition::And { .. }) {
                    inferred
                } else {
                    convert(&inferred, &self.functions)?
                };
                let Proposition::And { left, right } = premise else {
                    return Err(format!("{path}: {rule} requires a conjunction"));
                };
                (
                    rule,
                    vec![proof_path],
                    if left_rule { *left } else { *right },
                    None,
                    None,
                )
            }
        };
        self.charge(&conclusion)?;
        if let Some(item) = &premise_conversion {
            self.charge(&item.left)?;
            self.charge(&item.right)?;
            self.charge(&item.common_normal_form)?;
        }
        let context_id = self.context_id(scope);
        let mut variables = scope
            .variables
            .iter()
            .map(|var| (var.name.as_str(), var.sort))
            .collect();
        self.steps.push(Step {
            id: path.to_owned(),
            rule,
            explanation: rule_explanation(rule, reference_id.as_deref()),
            context_id,
            conclusion_sort: Sort::Prop,
            premises,
            conclusion_text: self.render_scoped(&conclusion, false, false, &mut variables),
            conclusion: conclusion.clone(),
            binder,
            discharged,
            discharged_cases,
            reference_id,
            substitutions,
            context,
            binder_sort,
            introduced_variable,
            introduced_hypothesis,
            provenance,
            law,
            premise_conversion,
            conclusion_conversion: None,
            commentary: Vec::new(),
        });
        Ok(conclusion)
    }
}

fn lemma_path(id: &str) -> String {
    format!("lemma[{id:?}].proof")
}
