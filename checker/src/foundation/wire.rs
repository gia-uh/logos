use super::term::Term;
use serde::{Deserialize, Serialize};

pub(crate) const FORMAT: &str = "logos-proof-v2";
pub(super) const FOUNDATION: &str = "logos-foundation-v1";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Artifact {
    pub format: String,
    pub foundation: String,
    pub declarations: Vec<Declaration>,
    pub target: String,
    pub program_ref: Option<String>,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Declaration {
    Definition {
        id: String,
        r#type: Term,
        body: Term,
    },
    Theorem {
        id: String,
        r#type: Term,
        body: Term,
    },
    Postulate {
        id: String,
        r#type: Term,
        origin: String,
    },
    Inductive {
        id: String,
        parameters: Vec<Term>,
        indices: Vec<Term>,
        sort: u32,
        constructors: Vec<Constructor>,
        eliminators: Vec<Eliminator>,
    },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Constructor {
    pub id: String,
    pub fields: Vec<Term>,
    pub indices: Vec<Term>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Eliminator {
    pub id: String,
    pub sort: u32,
}

#[derive(Serialize)]
pub(crate) struct Assumption {
    pub id: String,
    pub origin: String,
    pub(super) r#type: Term,
}

#[derive(Serialize)]
pub(crate) struct Judgment {
    pub protocol_version: u32,
    pub format: &'static str,
    pub foundation: &'static str,
    pub status: &'static str,
    pub target: String,
    pub(super) r#type: Term,
    pub assumptions: Vec<Assumption>,
    pub unverified_program_ref: Option<String>,
}
