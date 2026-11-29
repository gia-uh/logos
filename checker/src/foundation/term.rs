use super::{Budget, Result};
use serde::{Deserialize, Deserializer, Serialize};
use std::{cell::RefCell, hash::Hasher, ops::Deref, rc::Rc};

const MAX_HEIGHT: u16 = 128;

// Verification-scoped exact hash-consing. A hit is decided by comparing the
// full tag and atom data, or the exact child Rc identities, never by hash
// equality: a collision can only turn a hit into a miss.
//
// Admission depends on tags and stable child IDs (each child's fixed slot),
// never on addresses, so an artifact's hit pattern and work accounting repeat
// exactly. The key encoding uses explicit widths and little-endian order, so it
// is the same on every target; bucket indices take only low hash bits, so they
// do not depend on pointer width. Buckets are four-way and a lookup examines at
// most SHARING_WAYS slots, so adversarial collisions cannot make one operation
// inspect more. A full bucket keeps the stock path instead of evicting, because
// evicting would invalidate the child IDs already held by parents.
const SHARING_BUCKETS: usize = 1 << 12;
const SHARING_WAYS: usize = 4;
const SHARING_SLOTS: usize = SHARING_BUCKETS * SHARING_WAYS;
const MAX_SHARED_ID: usize = 128;
const NO_ID: u32 = u32::MAX;

thread_local! {
    static SHARING: RefCell<Option<Interner>> = const { RefCell::new(None) };
}

struct Interner {
    slots: Box<[Option<Entry>]>,
    #[cfg(test)]
    probes: usize,
    #[cfg(test)]
    entries: usize,
}

struct Entry {
    term: Term,
}

// FNV-1a with fixed parameters: the admission decision must not depend on the
// process, the allocator or the standard library's hasher.
struct Fnv(u64);

impl Fnv {
    fn new() -> Self {
        Self(0xcbf2_9ce4_8422_2325)
    }

    // Payloads are written with an explicit width and little-endian order, so
    // the byte stream is identical on any target. Tags are single bytes in the
    // fixed order below.
    fn byte(&mut self, value: u8) {
        self.write(&[value]);
    }

    fn bytes(&mut self, value: &[u8]) {
        self.write(value);
    }

    fn u32_le(&mut self, value: u32) {
        self.write(&value.to_le_bytes());
    }

    fn u64_le(&mut self, value: u64) {
        self.write(&value.to_le_bytes());
    }
}

impl Hasher for Fnv {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.0 ^= u64::from(*byte);
            self.0 = self.0.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
}

fn hash_node(node: &Node) -> Option<u64> {
    use Node::*;
    let mut hash = Fnv::new();
    match node {
        Var { index } => {
            // A var index is a fixed 64-bit little-endian key, independent of
            // pointer width and native endianness.
            hash.byte(0);
            hash.u64_le(*index as u64);
        }
        Global { id } => {
            // A long identifier is copied on every construction, so sharing it
            // would add quadratic work and a long comparison on every hit.
            if id.len() > MAX_SHARED_ID {
                return None;
            }
            hash.byte(1);
            hash.bytes(id.as_bytes());
            // The standard str hash ends the bytes with 0xff; keep that exact
            // terminator so an identifier cannot collide with a longer one.
            hash.byte(0xff);
        }
        Universe { level } => {
            hash.byte(2);
            hash.u32_le(*level);
        }
        Pi { domain, body } => {
            hash.byte(3);
            hash_children(&mut hash, domain, body)?;
        }
        Lambda { domain, body } => {
            hash.byte(4);
            hash_children(&mut hash, domain, body)?;
        }
        App { function, argument } => {
            hash.byte(5);
            hash_children(&mut hash, function, argument)?;
        }
    }
    Some(hash.finish())
}

fn hash_children(hash: &mut Fnv, first: &Term, second: &Term) -> Option<()> {
    // Without a canonical child ID there is no stable key, so the compound is
    // not admitted: its own ID stays absent too, and sharing stays exact.
    // Each slot is a fixed 32-bit little-endian key.
    hash.u32_le(first.interned_id()?);
    hash.u32_le(second.interned_id()?);
    Some(())
}

impl Entry {
    fn matches(&self, node: &Node) -> bool {
        use Node::*;
        match (&*self.term, node) {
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
            ) => Rc::ptr_eq(&a.node, &c.node) && Rc::ptr_eq(&b.node, &d.node),
            _ => false,
        }
    }
}

impl Interner {
    fn new() -> Self {
        Self {
            slots: (0..SHARING_SLOTS).map(|_| None).collect(),
            #[cfg(test)]
            probes: 0,
            #[cfg(test)]
            entries: 0,
        }
    }

    fn intern(&mut self, node: Node, height: u16) -> Term {
        let Some(hash) = hash_node(&node) else {
            return Term::fresh(node, height);
        };
        // Mask in u64 before narrowing: the bucket uses only the low bits of
        // the 64-bit hash, so the index cannot depend on pointer width.
        let base = ((hash & (SHARING_BUCKETS as u64 - 1)) as usize) * SHARING_WAYS;
        let mut free = None;
        for way in 0..SHARING_WAYS {
            #[cfg(test)]
            {
                self.probes += 1;
            }
            match &self.slots[base + way] {
                None => {
                    free = Some(base + way);
                    break;
                }
                Some(entry) if entry.matches(&node) => return entry.term.clone(),
                Some(_) => {}
            }
        }
        let Some(slot) = free else {
            return Term::fresh(node, height);
        };
        let term = Term {
            node: Rc::new(node),
            height,
            id: slot as u32,
        };
        self.slots[slot] = Some(Entry { term: term.clone() });
        #[cfg(test)]
        {
            self.entries += 1;
        }
        term
    }
}

pub(super) fn start_sharing() {
    SHARING.with(|cell| *cell.borrow_mut() = Some(Interner::new()));
}

pub(super) fn stop_sharing() {
    SHARING.with(|cell| cell.borrow_mut().take());
}

#[cfg(test)]
pub(super) fn sharing_active() -> bool {
    SHARING.with(|cell| cell.borrow().is_some())
}

#[derive(Clone, Debug, Serialize)]
#[serde(transparent)]
pub(super) struct Term {
    node: Rc<Node>,
    #[serde(skip)]
    height: u16,
    // Fixed slot of the canonical node, or NO_ID when this term was not
    // admitted. IDs are never reused inside one verification.
    #[serde(skip)]
    id: u32,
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
        Ok(Self::intern(node, height))
    }

    // A fresh node is the stock construction: no table lookup and no extra
    // logical work. Every caller that cannot share falls back to it.
    fn fresh(node: Node, height: u16) -> Self {
        Self {
            node: Rc::new(node),
            height,
            id: NO_ID,
        }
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
        Self::intern(node, 1)
    }

    fn intern(node: Node, height: u16) -> Self {
        SHARING.with(|cell| match cell.borrow_mut().as_mut() {
            Some(inter) => inter.intern(node, height),
            None => Self::fresh(node, height),
        })
    }

    fn interned_id(&self) -> Option<u32> {
        (self.id != NO_ID).then_some(self.id)
    }

    // Exact identity: a synonym for syntactic equality, because two canonical
    // terms share a node only when their tag, atom data and children do.
    pub(super) fn is_same(&self, other: &Term) -> bool {
        Rc::ptr_eq(&self.node, &other.node)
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Weak;

    fn pi(domain: Term, body: Term) -> Term {
        Term::new(Node::Pi { domain, body }).unwrap()
    }

    fn bucket_of(node: &Node) -> usize {
        (hash_node(node).unwrap() & (SHARING_BUCKETS as u64 - 1)) as usize
    }

    #[test]
    fn hash_keys_are_pinned_to_fixed_little_endian_bytes() {
        // These constants are the exact FNV-1a stream the checker admitted
        // before the encoding was made explicit. A change here changes which
        // terms share, so the vector is deliberately fixed.
        assert_eq!(
            hash_node(&Node::Var { index: 0 }),
            Some(0xe604_823a_2490_29bf)
        );
        assert_eq!(
            hash_node(&Node::Var { index: 7 }),
            Some(0x0d29_10fa_d805_22d8)
        );
        assert_eq!(
            hash_node(&Node::Var { index: 4096 }),
            Some(0x3b2c_3adf_41cd_576f)
        );
        assert_eq!(
            hash_node(&Node::Universe { level: 3 }),
            Some(0x9e14_c236_7600_7aa6)
        );
        assert_eq!(
            hash_node(&Node::Global { id: "x".into() }),
            Some(0xd12b_0e18_6799_e1d9)
        );
        assert_eq!(
            hash_node(&Node::Global {
                id: "scoped".into()
            }),
            Some(0xe920_d01c_21f7_4da1)
        );
        assert_eq!(
            hash_node(&Node::Global {
                id: "x".repeat(MAX_SHARED_ID + 1)
            }),
            None
        );
    }

    #[test]
    fn compound_hash_keys_use_fixed_width_child_slots() {
        let mut inter = Interner::new();
        let first = inter.intern(Node::Var { index: 0 }, 1);
        let second = inter.intern(Node::Var { index: 1 }, 1);
        // The slot IDs depend only on the 64-bit hash and the low-bit mask, so
        // they are the same on 32- and 64-bit targets.
        assert_eq!((first.id, second.id), (9980, 15992));
        assert_eq!(
            hash_node(&Node::App {
                function: first.clone(),
                argument: second.clone(),
            }),
            Some(0x9521_a361_1c64_afec)
        );
        assert_eq!(
            hash_node(&Node::Pi {
                domain: second.clone(),
                body: first.clone(),
            }),
            Some(0x3238_ed66_b11f_b9e6)
        );
        assert_eq!(
            hash_node(&Node::Lambda {
                domain: first.clone(),
                body: first,
            }),
            Some(0x8d76_022c_e567_5703)
        );
    }

    #[test]
    fn identical_copies_share_only_with_the_same_tag_and_children() {
        start_sharing();
        let a = pi(Term::var(0), Term::var(1));
        let b = pi(Term::var(0), Term::var(1));
        assert!(a.is_same(&b));
        let lambda = Term::new(Node::Lambda {
            domain: Term::var(0),
            body: Term::var(1),
        })
        .unwrap();
        assert!(!a.is_same(&lambda), "a different head tag never shares");
        let other = pi(Term::var(0), Term::var(2));
        assert!(!a.is_same(&other), "a different binder index never shares");
        assert!(!Term::var(0).is_same(&Term::var(1)));
        stop_sharing();
    }

    #[test]
    fn long_global_ids_are_not_admitted() {
        start_sharing();
        let long = "x".repeat(MAX_SHARED_ID + 1);
        let a = Term::global(&long);
        let b = Term::global(&long);
        assert!(!a.is_same(&b));
        assert_eq!(a.interned_id(), None);
        let edge = "y".repeat(MAX_SHARED_ID);
        assert!(Term::global(&edge).is_same(&Term::global(&edge)));
        stop_sharing();
    }

    #[test]
    fn compound_without_a_canonical_child_is_not_shared() {
        start_sharing();
        let loose = Term::fresh(Node::Var { index: 0 }, 1);
        assert_eq!(loose.interned_id(), None);
        let a = Term::new(Node::App {
            function: loose.clone(),
            argument: Term::var(1),
        })
        .unwrap();
        let b = Term::new(Node::App {
            function: loose,
            argument: Term::var(1),
        })
        .unwrap();
        assert_eq!(a.interned_id(), None);
        assert!(!a.is_same(&b));
        stop_sharing();
    }

    #[test]
    fn adversarial_collisions_are_bounded_and_never_misidentify() {
        let mut inter = Interner::new();
        let mut chosen = Vec::new();
        for index in 0.. {
            if bucket_of(&Node::Var { index }) == 0 {
                chosen.push(index);
                if chosen.len() == SHARING_WAYS + 1 {
                    break;
                }
            }
        }
        let mut admitted = Vec::new();
        for &index in &chosen[..SHARING_WAYS] {
            admitted.push(inter.intern(Node::Var { index }, 1));
            assert!(admitted.last().unwrap().interned_id().is_some());
        }
        inter.probes = 0;
        let rejected = inter.intern(
            Node::Var {
                index: chosen[SHARING_WAYS],
            },
            1,
        );
        assert_eq!(rejected.interned_id(), None, "a full bucket stays stock");
        assert_eq!(
            inter.probes, SHARING_WAYS,
            "one lookup inspects at most one bucket"
        );
        inter.probes = 0;
        let again = inter.intern(Node::Var { index: chosen[0] }, 1);
        assert!(
            again.is_same(&admitted[0]),
            "a hit returns the canonical term"
        );
        assert!(inter.probes <= SHARING_WAYS);
    }

    #[test]
    fn saturated_table_falls_back_to_fresh_terms() {
        let mut inter = Interner::new();
        let mut groups: Vec<Vec<usize>> = vec![Vec::new(); SHARING_BUCKETS];
        let mut full = 0;
        let mut index = 0;
        while full < SHARING_BUCKETS {
            let node = Node::Var { index };
            let bucket = bucket_of(&node);
            if groups[bucket].len() < SHARING_WAYS {
                groups[bucket].push(index);
                if groups[bucket].len() == SHARING_WAYS {
                    full += 1;
                }
            }
            index += 1;
        }
        for group in &groups {
            for &index in group {
                assert!(inter.intern(Node::Var { index }, 1).interned_id().is_some());
            }
        }
        assert_eq!(inter.entries, SHARING_SLOTS);
        let fresh = inter.intern(Node::Var { index }, 1);
        assert_eq!(fresh.interned_id(), None);
        inter.probes = 0;
        assert!(
            inter
                .intern(Node::Var { index: 0 }, 1)
                .interned_id()
                .is_some()
        );
        assert!(inter.probes <= SHARING_WAYS);
    }

    #[test]
    fn scope_drops_every_retained_node() {
        start_sharing();
        let weak: Weak<Node> = {
            let term = Term::global("scoped");
            Rc::downgrade(&term.node)
        };
        assert!(weak.upgrade().is_some(), "the table keeps the node alive");
        stop_sharing();
        assert!(weak.upgrade().is_none(), "no cross-verification retention");
    }

    #[test]
    fn admission_is_reproducible_across_sessions() {
        let session = || {
            start_sharing();
            let atom = Term::var(7);
            let app = Term::new(Node::App {
                function: Term::var(1),
                argument: Term::var(2),
            })
            .unwrap();
            let copy = Term::new(Node::App {
                function: Term::var(1),
                argument: Term::var(2),
            })
            .unwrap();
            assert!(app.is_same(&copy));
            let ids = (atom.id, app.id, copy.id);
            stop_sharing();
            ids
        };
        assert_eq!(session(), session());
    }
}
