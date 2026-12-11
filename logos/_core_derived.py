"""Python proofs for the twelve core laws that v1 can derive.

The Rust checker still owns the other core laws. This module builds the twelve
proofs from the retained calculus, closes each one with explicit
quantification, and specializes a lemma with ``theorem_ref`` plus
``forall_elim``. Nothing here is public API: callers keep the existing authoring
calls, and a later stage routes the retired law identifiers through
``_cite``.

The proofs are kept in dependency order. A lemma that needs another derived
lemma cites the checked theorem, never the retired ``core_law`` identifier.
"""

from __future__ import annotations

from logos.expr import (
    Add,
    Eq,
    Expr,
    ForallNode,
    Implies,
    Le,
    Len,
    Lit,
    Lt,
    Not,
    Nth,
    Or,
    Sorted,
    Var,
)
from logos.kernel import (
    CaseAnalysis,
    CoreLaw,
    EqSubst,
    ExFalso,
    ForallElim,
    ForallIntro,
    HypRef,
    ImpliesElim,
    ImpliesIntro,
    NotElim,
    NotIntro,
    OrIntroL,
    OrIntroR,
    ProofTerm,
    Refl,
    TheoremRef,
)
from logos.sequence import Seq
from logos.theorem import Theorem, check

#: The twelve laws this module derives, in dependency order.
DERIVED_LAWS = (
    "eq_symm",
    "lt_trans",
    "lt_neq",
    "lt_decidable",
    "not_lt_le",
    "lt_dne",
    "eq_of_not_lt_not_lt",
    "le_total",
    "lt_add_one_le",
    "sorted_lower",
    "sorted_upper",
    "sorted_gap",
)

_LEMMAS: dict[str, Theorem] = {}
_PARTS: dict[str, tuple[tuple[Var, ...], Expr]] = {}


def _int(name: str) -> Var:
    return Var(name, int)


def _seq(name: str) -> Var:
    return Var(name, Seq)


def _forall(variables: tuple[Var, ...], body: Expr) -> Expr:
    for variable in reversed(variables):
        body = ForallNode(variable, body)
    return body


def _close(variables: tuple[Var, ...], proof: ProofTerm) -> ProofTerm:
    for variable in reversed(variables):
        proof = ForallIntro(variable, proof)
    return proof


def _intro(premises: tuple[tuple[Expr, str], ...], proof: ProofTerm) -> ProofTerm:
    for premise, binder in reversed(premises):
        proof = ImpliesIntro(premise, binder, proof)
    return proof


def _apply(proof: ProofTerm, *premises: ProofTerm) -> ProofTerm:
    for premise in premises:
        proof = ImpliesElim(proof, premise)
    return proof


def _cite(name: str, *arguments: Expr) -> ProofTerm:
    """A proof of ``name`` at ``arguments`` through a checked theorem."""
    proof: ProofTerm = TheoremRef(_lemma(name))
    for argument in arguments:
        proof = ForallElim(proof, argument)
    return proof


def _eq_symm() -> tuple[tuple[Var, ...], Expr, ProofTerm]:
    a, b, x = _int("a"), _int("b"), _int("x")
    variables = (a, b)
    body = Implies(Eq(a, b), Eq(b, a))
    proof = _close(
        variables,
        ImpliesIntro(
            Eq(a, b),
            "p",
            EqSubst(HypRef("p"), x, Eq(x, a), Refl(a)),
        ),
    )
    return variables, body, proof


def _lt_trans() -> tuple[tuple[Var, ...], Expr, ProofTerm]:
    a, b, c = _int("a"), _int("b"), _int("c")
    variables = (a, b, c)
    body = Implies(Lt(a, b), Implies(Lt(b, c), Lt(a, c)))
    proof = _close(
        variables,
        _intro(
            ((Lt(a, b), "ab"), (Lt(b, c), "bc")),
            _apply(
                CoreLaw("le_lt_trans", (a, b, c)),
                _apply(CoreLaw("lt_to_le", (a, b)), HypRef("ab")),
                HypRef("bc"),
            ),
        ),
    )
    return variables, body, proof


def _lt_neq() -> tuple[tuple[Var, ...], Expr, ProofTerm]:
    a, b, x = _int("a"), _int("b"), _int("x")
    variables = (a, b)
    body = Implies(Lt(a, b), Not(Eq(a, b)))
    contradiction = NotElim(
        CoreLaw("lt_irrefl", (b,)),
        EqSubst(HypRef("e"), x, Lt(x, b), HypRef("ab")),
    )
    proof = _close(
        variables,
        ImpliesIntro(Lt(a, b), "ab", NotIntro(ImpliesIntro(Eq(a, b), "e", contradiction))),
    )
    return variables, body, proof


def _lt_decidable() -> tuple[tuple[Var, ...], Expr, ProofTerm]:
    a, b, x = _int("a"), _int("b"), _int("x")
    variables = (a, b)
    less = Lt(a, b)
    body = Or(less, Not(less))
    equality_case = NotIntro(
        ImpliesIntro(
            less,
            "pos",
            NotElim(
                CoreLaw("lt_irrefl", (b,)),
                EqSubst(HypRef("tri2"), x, Lt(x, b), HypRef("pos")),
            ),
        )
    )
    greater_case = NotIntro(
        ImpliesIntro(
            less,
            "pos",
            NotElim(
                CoreLaw("lt_irrefl", (a,)),
                _apply(_cite("lt_trans", a, b, a), HypRef("pos"), HypRef("tri2")),
            ),
        )
    )
    rest = CaseAnalysis(
        HypRef("tri1"),
        "tri2",
        OrIntroR(less, equality_case),
        OrIntroR(less, greater_case),
    )
    proof = _close(
        variables,
        CaseAnalysis(
            CoreLaw("lt_trichotomy", (a, b)),
            "tri1",
            OrIntroL(HypRef("tri1"), Not(less)),
            rest,
        ),
    )
    return variables, body, proof


def _not_lt_le() -> tuple[tuple[Var, ...], Expr, ProofTerm]:
    a, b, x = _int("a"), _int("b"), _int("x")
    variables = (a, b)
    negated = Not(Lt(a, b))
    body = Implies(negated, Le(b, a))
    impossible = ExFalso(NotElim(HypRef("neg"), HypRef("tri1")), Le(b, a))
    equality_case = EqSubst(HypRef("tri2"), x, Le(x, a), CoreLaw("le_refl", (a,)))
    greater_case = _apply(CoreLaw("lt_to_le", (b, a)), HypRef("tri2"))
    rest = CaseAnalysis(HypRef("tri1"), "tri2", equality_case, greater_case)
    proof = _close(
        variables,
        ImpliesIntro(
            negated,
            "neg",
            CaseAnalysis(CoreLaw("lt_trichotomy", (a, b)), "tri1", impossible, rest),
        ),
    )
    return variables, body, proof


def _lt_dne() -> tuple[tuple[Var, ...], Expr, ProofTerm]:
    a, b = _int("a"), _int("b")
    variables = (a, b)
    less = Lt(a, b)
    negated = Not(less)
    body = Implies(Not(negated), less)
    proof = _close(
        variables,
        ImpliesIntro(
            Not(negated),
            "nn",
            CaseAnalysis(
                _cite("lt_decidable", a, b),
                "k",
                HypRef("k"),
                ExFalso(NotElim(HypRef("nn"), HypRef("k")), less),
            ),
        ),
    )
    return variables, body, proof


def _eq_of_not_lt_not_lt() -> tuple[tuple[Var, ...], Expr, ProofTerm]:
    a, b = _int("a"), _int("b")
    variables = (a, b)
    body = Implies(Not(Lt(a, b)), Implies(Not(Lt(b, a)), Eq(a, b)))
    proof = _close(
        variables,
        _intro(
            ((Not(Lt(a, b)), "nab"), (Not(Lt(b, a)), "nba")),
            _apply(
                CoreLaw("le_antisymm", (a, b)),
                _apply(_cite("not_lt_le", b, a), HypRef("nba")),
                _apply(_cite("not_lt_le", a, b), HypRef("nab")),
            ),
        ),
    )
    return variables, body, proof


def _le_total() -> tuple[tuple[Var, ...], Expr, ProofTerm]:
    a, b, x = _int("a"), _int("b"), _int("x")
    variables = (a, b)
    body = Or(Le(a, b), Le(b, a))
    left = OrIntroL(_apply(CoreLaw("lt_to_le", (a, b)), HypRef("tri1")), Le(b, a))
    equality_case = OrIntroL(
        EqSubst(HypRef("tri2"), x, Le(a, x), CoreLaw("le_refl", (a,))),
        Le(b, a),
    )
    right = OrIntroR(Le(a, b), _apply(CoreLaw("lt_to_le", (b, a)), HypRef("tri2")))
    rest = CaseAnalysis(HypRef("tri1"), "tri2", equality_case, right)
    proof = _close(
        variables,
        CaseAnalysis(CoreLaw("lt_trichotomy", (a, b)), "tri1", left, rest),
    )
    return variables, body, proof


def _lt_add_one_le() -> tuple[tuple[Var, ...], Expr, ProofTerm]:
    a, b = _int("a"), _int("b")
    variables = (a, b)
    body = Implies(Lt(a, Add(b, Lit(1))), Le(a, b))
    proof = _close(
        variables,
        ImpliesIntro(
            Lt(a, Add(b, Lit(1))),
            "p",
            _apply(
                _cite("not_lt_le", b, a),
                _apply(CoreLaw("lt_succ_fwd", (a, b)), HypRef("p")),
            ),
        ),
    )
    return variables, body, proof


def _sorted_lower() -> tuple[tuple[Var, ...], Expr, ProofTerm]:
    s, a, b, c = _seq("s"), _int("a"), _int("b"), _int("c")
    variables = (s, a, b, c)
    lower, upper = Nth(s, a), Nth(s, b)
    body = Implies(
        Sorted(s),
        Implies(
            Le(Lit(0), a),
            Implies(
                Le(a, b),
                Implies(Lt(b, Len(s)), Implies(Lt(upper, c), Lt(lower, c))),
            ),
        ),
    )
    order = _apply(
        CoreLaw("sorted_elim", (s, a, b)),
        HypRef("srt"),
        HypRef("z"),
        HypRef("ab"),
        HypRef("len"),
    )
    proof = _close(
        variables,
        _intro(
            (
                (Sorted(s), "srt"),
                (Le(Lit(0), a), "z"),
                (Le(a, b), "ab"),
                (Lt(b, Len(s)), "len"),
                (Lt(upper, c), "cut"),
            ),
            _apply(CoreLaw("le_lt_trans", (lower, upper, c)), order, HypRef("cut")),
        ),
    )
    return variables, body, proof


def _sorted_upper() -> tuple[tuple[Var, ...], Expr, ProofTerm]:
    s, a, b, c = _seq("s"), _int("a"), _int("b"), _int("c")
    variables = (s, a, b, c)
    lower, upper = Nth(s, a), Nth(s, b)
    body = Implies(
        Sorted(s),
        Implies(
            Le(Lit(0), a),
            Implies(
                Le(a, b),
                Implies(Lt(b, Len(s)), Implies(Lt(c, lower), Lt(c, upper))),
            ),
        ),
    )
    order = _apply(
        CoreLaw("sorted_elim", (s, a, b)),
        HypRef("srt"),
        HypRef("z"),
        HypRef("ab"),
        HypRef("len"),
    )
    proof = _close(
        variables,
        _intro(
            (
                (Sorted(s), "srt"),
                (Le(Lit(0), a), "z"),
                (Le(a, b), "ab"),
                (Lt(b, Len(s)), "len"),
                (Lt(c, lower), "cut"),
            ),
            _apply(CoreLaw("lt_le_trans", (c, lower, upper)), HypRef("cut"), order),
        ),
    )
    return variables, body, proof


def _sorted_gap() -> tuple[tuple[Var, ...], Expr, ProofTerm]:
    s, a, b, c = _seq("s"), _int("a"), _int("b"), _int("c")
    index_low, index_high, index, x = (
        _int("i"),
        _int("i"),
        _int("i"),
        _int("x"),
    )
    variables = (s, a, b, c)
    lower_cut = ForallNode(
        index_low,
        Implies(Le(Lit(0), index_low), Implies(Lt(index_low, a), Lt(Nth(s, index_low), c))),
    )
    upper_cut = ForallNode(
        index_high,
        Implies(Le(b, index_high), Implies(Lt(index_high, Len(s)), Lt(c, Nth(s, index_high)))),
    )
    absent = ForallNode(
        index,
        Implies(
            Le(Lit(0), index),
            Implies(Lt(index, Len(s)), Not(Eq(Nth(s, index), c))),
        ),
    )
    body = Implies(
        Sorted(s),
        Implies(
            Le(Lit(0), a),
            Implies(
                Le(a, b),
                Implies(
                    Le(b, Len(s)),
                    Implies(lower_cut, Implies(upper_cut, Implies(Le(b, a), absent))),
                ),
            ),
        ),
    )
    element = Nth(s, index)
    below = Lt(index, a)
    left = _apply(
        _cite("lt_neq", element, c),
        _apply(ForallElim(HypRef("low"), index), HypRef("iz"), HypRef("case")),
    )
    above = _apply(
        CoreLaw("le_trans", (b, a, index)),
        HypRef("ba"),
        _apply(_cite("not_lt_le", index, a), HypRef("case")),
    )
    cut = _apply(ForallElim(HypRef("high"), index), above, HypRef("ilen"))
    right = NotIntro(
        ImpliesIntro(
            Eq(element, c),
            "e",
            NotElim(
                CoreLaw("lt_irrefl", (c,)),
                EqSubst(HypRef("e"), x, Lt(c, x), cut),
            ),
        )
    )
    cases = CaseAnalysis(_cite("lt_decidable", index, a), "case", left, right)
    tail = ForallIntro(
        index,
        ImpliesIntro(
            Le(Lit(0), index),
            "iz",
            ImpliesIntro(Lt(index, Len(s)), "ilen", cases),
        ),
    )
    proof = _close(
        variables,
        _intro(
            (
                (Sorted(s), "srt"),
                (Le(Lit(0), a), "lo"),
                (Le(a, b), "ab"),
                (Le(b, Len(s)), "end"),
                (lower_cut, "low"),
                (upper_cut, "high"),
                (Le(b, a), "ba"),
            ),
            tail,
        ),
    )
    return variables, body, proof


_BUILDERS = {
    "eq_symm": _eq_symm,
    "lt_trans": _lt_trans,
    "lt_neq": _lt_neq,
    "lt_decidable": _lt_decidable,
    "not_lt_le": _not_lt_le,
    "lt_dne": _lt_dne,
    "eq_of_not_lt_not_lt": _eq_of_not_lt_not_lt,
    "le_total": _le_total,
    "lt_add_one_le": _lt_add_one_le,
    "sorted_lower": _sorted_lower,
    "sorted_upper": _sorted_upper,
    "sorted_gap": _sorted_gap,
}


def _parts(name: str) -> tuple[tuple[Var, ...], Expr, ProofTerm]:
    if name not in _BUILDERS:
        raise ValueError(f"unknown derived core law {name!r}")
    variables, body, proof = _BUILDERS[name]()
    _PARTS[name] = (variables, body)
    return variables, body, proof


def _lemma(name: str) -> Theorem:
    """Build, check and cache one derived lemma."""
    if name in _LEMMAS:
        return _LEMMAS[name]
    variables, body, proof = _parts(name)
    theorem = Theorem(_forall(variables, body), name=f"derived_{name}")
    theorem.proof([lambda goal: proof])
    check(theorem)
    _LEMMAS[name] = theorem
    return theorem


def _instance(name: str) -> tuple[Expr, ProofTerm]:
    """The lemma's body with its own variables free, and a proof of it."""
    variables, body, _ = _parts(name)
    return body, _cite(name, *variables)


def _check_all() -> tuple[Theorem, ...]:
    return tuple(_lemma(name) for name in DERIVED_LAWS)
