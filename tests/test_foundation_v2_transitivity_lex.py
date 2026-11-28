"""Replay the conditional lexicographic transitivity kernel.

The module relates ``compare a b``, ``compare b c`` and ``compare a c`` through
the ``Order.chain`` triples, first for the lexicographic product and then for
the one-step ``more``/``more`` unfold. Neither lemma assumes the digit chain;
that rung is passed in as a hypothesis and still has to be proved.
"""

import copy

import pytest

from logos.foundation_v2.arithmetic import _required_declarations
from logos.foundation_v2.arithmetic_computational_lex import _declarations
from tests.test_foundation_v2_transitivity import _provider, _replay


def _declared():
    return _provider() + _declarations()


def _target(name):
    return {declaration["id"]: declaration for declaration in _declarations()}[name]


@pytest.mark.parametrize("strict", [True, False])
def test_lex_chain_has_no_assumptions(tmp_path, strict):
    declarations = _declared()
    target = _target("Order.lexChain")
    _replay(
        tmp_path, _required_declarations(declarations, [target["id"]]), target,
        strict=strict,
    )


@pytest.mark.parametrize("strict", [True, False])
def test_more_more_chain_has_no_assumptions(tmp_path, strict):
    declarations = _declared()
    target = _target("Positive.compareMoreMoreChain")
    _replay(
        tmp_path, _required_declarations(declarations, [target["id"]]), target,
        strict=strict,
    )


def test_wrong_product_triple_is_rejected(tmp_path):
    """A chain constructor whose result index does not match must not check.

    The mutant changes ``Order.chain.ltLt`` to end in ``greater``; the
    lexicographic lemma then cannot produce it for a ``less`` product.
    """
    declarations = copy.deepcopy(_declared())
    chain = {d["id"]: d for d in declarations}["Order.chain"]
    for constructor in chain["constructors"]:
        if constructor["id"] == "Order.chain.ltLt":
            constructor["indices"][2] = {"tag": "global", "id": "Order.greater"}
    target = _target("Order.lexChain")
    _replay(
        tmp_path, _required_declarations(declarations, [target["id"]]), target,
        expected_exit=1, expect="type mismatch",
    )
