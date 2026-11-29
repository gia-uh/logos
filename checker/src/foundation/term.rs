use super::{Budget, Result};
use serde::{Deserialize, Deserializer, Serialize};
use std::{ops::Deref, rc::Rc};

const MAX_HEIGHT: u16 = 128;

#[derive(Clone, Debug, Serialize)]
#[serde(transparent)]
pub(super) struct Term {
    node: Rc<Node>,
    #[serde(skip)]
    height: u16,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "tag", rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Node {
    Var { index: usize },
    Global { id: String },
    Universe { level: u32 },
    Pi { domain: Term, body: Term },
    Lambda { domain: Term, body: Term },
    App { function: Term, argument: Term },
}

impl<'de> Deserialize<'de> for Term {
    fn deserialize<D: Deserializer<'de>>(source: D) -> std::result::Result<Self, D::Error> {
        Self::new(Node::deserialize(source)?).map_err(serde::de::Error::custom)
    }
}

impl Deref for Term {
    type Target = Node;
    fn deref(&self) -> &Node {
        &self.node
    }
}

impl Term {
    pub(super) fn new(node: Node) -> Result<Self> {
        use Node::*;
        let height = 1 + match &node {
            Pi { domain, body } | Lambda { domain, body } => domain.height.max(body.height),
            App { function, argument } => function.height.max(argument.height),
            _ => 0,
        };
        if height > MAX_HEIGHT {
            return Err("term depth limit exceeded".into());
        }
        Ok(Self {
            node: Rc::new(node),
            height,
        })
    }

    pub(super) fn height(&self) -> u16 {
        self.height
    }

    pub(super) fn global(id: &str) -> Self {
        Self::atom(Node::Global { id: id.into() })
    }

    pub(super) fn var(index: usize) -> Self {
        Self::atom(Node::Var { index })
    }

    pub(super) fn universe(level: u32) -> Self {
        Self::atom(Node::Universe { level })
    }

    fn atom(node: Node) -> Self {
        Self {
            node: Rc::new(node),
            height: 1,
        }
    }

    pub(super) fn pi(domain: Term, body: Term) -> Result<Self> {
        Self::new(Node::Pi { domain, body })
    }

    pub(super) fn apply(self, args: impl IntoIterator<Item = Term>) -> Result<Self> {
        args.into_iter().try_fold(self, |function, argument| {
            Self::new(Node::App { function, argument })
        })
    }

    pub(super) fn spine(&self) -> (&Term, Vec<Term>) {
        let mut head = self;
        let mut args = Vec::new();
        while let Node::App { function, argument } = &**head {
            args.push(argument.clone());
            head = function;
        }
        args.reverse();
        (head, args)
    }

    fn map_locals(
        &self,
        budget: &Budget,
        depth: usize,
        f: &impl Fn(usize, usize) -> Result<Term>,
    ) -> Result<Self> {
        budget.tick()?;
        use Node::*;
        match &**self {
            Var { index } if *index >= depth => f(*index, depth),
            Pi { domain, body } => Self::pi(
                domain.map_locals(budget, depth, f)?,
                body.map_locals(budget, depth + 1, f)?,
            ),
            Lambda { domain, body } => Self::new(Lambda {
                domain: domain.map_locals(budget, depth, f)?,
                body: body.map_locals(budget, depth + 1, f)?,
            }),
            App { function, argument } => function
                .map_locals(budget, depth, f)?
                .apply([argument.map_locals(budget, depth, f)?]),
            _ => Ok(self.clone()),
        }
    }

    pub(super) fn lift(&self, budget: &Budget, amount: usize) -> Result<Self> {
        if amount == 0 {
            return Ok(self.clone());
        }
        self.map_locals(budget, 0, &|index, _| {
            Ok(Self::var(
                index.checked_add(amount).ok_or("local index overflow")?,
            ))
        })
    }

    // Arguments are ordered from oldest to newest in the replaced context.
    pub(super) fn instantiate(&self, budget: &Budget, args: &[Term]) -> Result<Self> {
        if args.is_empty() {
            return Ok(self.clone());
        }
        self.map_locals(budget, 0, &|index, depth| {
            let loose = index - depth;
            if loose < args.len() {
                args[args.len() - 1 - loose].lift(budget, depth)
            } else {
                Ok(Self::var(index - args.len()))
            }
        })
    }

    pub(super) fn visit_globals(&self, budget: &Budget, f: &mut impl FnMut(&str)) -> Result<()> {
        budget.tick()?;
        use Node::*;
        match &**self {
            Global { id } => f(id),
            Pi { domain, body } | Lambda { domain, body } => {
                domain.visit_globals(budget, f)?;
                body.visit_globals(budget, f)?;
            }
            App { function, argument } => {
                function.visit_globals(budget, f)?;
                argument.visit_globals(budget, f)?;
            }
            _ => {}
        }
        Ok(())
    }
}
