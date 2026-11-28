"""Replay the conditional lexicographic transitivity kernel.

The module relates ``compare a b``, ``compare b c`` and ``compare a c`` through
the ``Order.chain`` triples: first for the lexicographic product, then for the
one-step ``more``/``more`` unfold, and finally for the digit comparator after a
three-bit factorisation. Every target is replayed under normal and strict mode
and must report no assumptions.
"""

import copy

import pytest

from logos.foundation_v2.arithmetic import _required_declarations
from logos.foundation_v2.arithmetic_computational_lex import _declarations
from tests.test_foundation_v2_transitivity import _provider, _replay

_TARGETS = (
    "Order.lexChain",
    "Order.lexChainLt",
    "Positive.compareMoreMoreChain",
    "Order.bit.compareChain",
    "Order.bitsCompareChain",
    "Digit.compareEqBits",
    "Digit.compareChain",
    "Positive.compareEqStep",
    "Magnitude.compareChainZero",
    "Magnitude.compareChainPositive",
    "Positive.chainOf",
)


def _declared():
    return _provider() + _declarations()


def _target(name):
    return {declaration["id"]: declaration for declaration in _declarations()}[name]


@pytest.mark.parametrize("name", _TARGETS)
@pytest.mark.parametrize("strict", [True, False])
def test_target_has_no_assumptions(tmp_path, name, strict):
    declarations = _declared()
    target = _target(name)
    _replay(
        tmp_path, _required_declarations(declarations, [target["id"]]), target,
        strict=strict,
    )


def _with_inconsistent_ltLt():
    declarations = copy.deepcopy(_declared())
    chain = {d["id"]: d for d in declarations}["Order.chain"]
    for constructor in chain["constructors"]:
        if constructor["id"] == "Order.chain.ltLt":
            constructor["indices"][2] = {"tag": "global", "id": "Order.greater"}
    return declarations


def test_wrong_product_triple_is_rejected(tmp_path):
    """A chain constructor whose result index does not match must not check.

    The mutant changes ``Order.chain.ltLt`` to end in ``greater``; the
    lexicographic lemma then cannot produce it for a ``less`` product.
    """
    declarations = _with_inconsistent_ltLt()
    target = _target("Order.lexChain")
    _replay(
        tmp_path, _required_declarations(declarations, [target["id"]]), target,
        expected_exit=1, expect="type mismatch",
    )


def test_inconsistent_chain_is_rejected_by_the_step(tmp_path):
    """An inconsistent low chain must break the more/more composition.

    ``Positive.compareMoreMoreChain`` feeds the low chain to ``Order.lexChain``
    in the equality case; the same forged ``Order.chain.ltLt`` makes that
    application ill-typed, so the mutant cannot check.
    """
    declarations = _with_inconsistent_ltLt()
    target = _target("Positive.compareMoreMoreChain")
    _replay(
        tmp_path, _required_declarations(declarations, [target["id"]]), target,
        expected_exit=1, expect="type mismatch",
    )

def test_wrong_strict_triple_is_rejected(tmp_path):
    """The strict fragment cannot carry a ``greater`` result into ``eqEq``."""
    declarations = copy.deepcopy(_declared())
    chain = {d["id"]: d for d in declarations}["Order.chainLt"]
    for constructor in chain["constructors"]:
        if constructor["id"] == "Order.chainLt.eqEq":
            constructor["indices"][2] = {"tag": "global", "id": "Order.greater"}
    target = _target("Order.lexChainLt")
    _replay(
        tmp_path, _required_declarations(declarations, [target["id"]]), target,
        expected_exit=1, expect="type mismatch",
    )
