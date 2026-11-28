"""Replay the computational comparator composition module.

The module proves the reusable composition kernel for the *computational*
order at ``Int.lt``/``Int.le`` (the order already registered by
``arithmetic_order``), so these tests replay its declarations as their own
v2 artifacts and require zero assumptions in normal and strict mode.
"""

import copy
import json
import os
import shutil
import subprocess

import pytest

from logos.foundation_v2.arithmetic import _arithmetic_declarations, _required_declarations
from logos.foundation_v2.arithmetic_computational_transitivity import _declarations
from logos.foundation_v2.arithmetic_order import _order_declarations
from tests.test_foundation_v2_math import _logic_fixture


def _checker():
    return os.environ.get("LOGOS_FOUNDATION_CHECKER") or shutil.which("logos")


def _replay(tmp_path, declarations, target, *, strict=True, expected_exit=0, expect=None):
    checker = _checker()
    if not checker:
        pytest.skip("An installed Logos v2 checker is required")
    artifact = {
        "format": "logos-proof-v2",
        "foundation": "logos-foundation-v1",
        "declarations": declarations,
        "target": target["id"],
    }
    command = [checker, "check", "--json", "-"]
    if strict:
        command.insert(2, "--strict")
    result = subprocess.run(
        command, input=json.dumps(artifact, separators=(",", ":")),
        cwd=tmp_path, text=True, capture_output=True, timeout=30,
    )
    assert result.returncode == expected_exit, result.stderr or result.stdout
    if expected_exit:
        error = json.loads(result.stderr)
        assert error["status"] == "error"
        assert expect in error["error"], error["error"]
        return None
    receipt = json.loads(result.stdout)
    assert receipt["protocol_version"] == 2
    assert receipt["status"] == "verified"
    assert receipt["target"] == target["id"]
    assert receipt["assumptions"] == []
    return receipt


def _provider():
    return _logic_fixture() + _arithmetic_declarations() + _order_declarations()


def _module_artifact(root):
    declarations = _provider() + _declarations()
    return _required_declarations(declarations, [root])


@pytest.mark.parametrize("strict", [True, False])
def test_composition_kernel_has_no_assumptions(tmp_path, strict):
    declarations = _provider() + _declarations()
    target = {declaration["id"]: declaration for declaration in _declarations()}["Order.tagLex"]
    _replay(tmp_path, _required_declarations(declarations, [target["id"]]), target, strict=strict)


@pytest.mark.parametrize("strict", [True, False])
def test_more_more_boundary_has_no_assumptions(tmp_path, strict):
    declarations = _provider() + _declarations()
    target = {declaration["id"]: declaration for declaration in _declarations()}["Positive.outerTag"]
    _replay(tmp_path, _required_declarations(declarations, [target["id"]]), target, strict=strict)


def _swap_lex_arguments(node):
    """Swap both arguments of every ``Order.lex`` application."""
    if isinstance(node, dict):
        if node.get("tag") == "app":
            function = _swap_lex_arguments(node["function"])
            argument = _swap_lex_arguments(node["argument"])
            if function.get("tag") == "app" and function.get("function") == {"tag": "global", "id": "Order.lex"}:
                outer = {"tag": "app", "function": function["function"], "argument": argument}
                return {"tag": "app", "function": outer, "argument": function["argument"]}
            return {"tag": "app", "function": function, "argument": argument}
        return {key: _swap_lex_arguments(value) for key, value in node.items()}
    if isinstance(node, list):
        return [_swap_lex_arguments(item) for item in node]
    return node


def test_mutated_boundary_is_rejected(tmp_path):
    declarations = [declaration for declaration in _provider() + _declarations()
                    if declaration["id"] != "Positive.outerTag"]
    original = {declaration["id"]: declaration for declaration in _declarations()}["Positive.outerTag"]
    mutated = copy.deepcopy(original)
    mutated["type"] = _swap_lex_arguments(mutated["type"])
    assert mutated["type"] != original["type"]
    artifact = declarations + [mutated]
    _replay(
        tmp_path, _required_declarations(artifact, [mutated["id"]]), mutated,
        expected_exit=1, expect="type mismatch",
    )


def test_digit_composition_is_universal(tmp_path):
    declarations = _provider() + _declarations()
    target = {declaration["id"]: declaration for declaration in _declarations()}["Digit.compareTag"]
    receipt = _replay(tmp_path, _required_declarations(declarations, [target["id"]]), target)
    assert receipt is not None


def test_whole_module_fits_the_frozen_budget(tmp_path):
    declarations = _provider() + _declarations()
    target = {declaration["id"]: declaration for declaration in _declarations()}["Positive.outerTag"]
    roots = [declaration["id"] for declaration in _declarations()]
    receipt = _replay(tmp_path, _required_declarations(declarations, roots), target)
    assert receipt is not None


def test_boundary_composition_is_over_budget(tmp_path):
    """The tag-level more/more composition is measured past the 250,000 cap.

    A signed chain has to rewrite a comparison tag across the ``more``/``more``
    boundary at every inductive level. The cheapest encoding measured here puts
    that single step at 419,789 work units, so the frozen checker refuses it
    before the chain itself is stated. This test pins that measurement; if it
    starts passing, the boundary became affordable and the row should be built.
    """
    from logos.foundation_v2.arithmetic import _app, _arrow, _lambda, _pi, _theorem
    from logos.foundation_v2.arithmetic_computational_transitivity import (
        _D, _P, _tag, _tag_equal, _tag_greater, _tag_less, _symm, _transport,
    )
    from logos.foundation_v2.arithmetic_induction import _eq, _refl
    from logos.foundation_v2.arithmetic_order import _CMP, _EQ, _GT, _LT

    def outer(lo, hi, lb, hb):
        return _app("Positive.compare", _app("Positive.more", lo, hi), _app("Positive.more", lb, hb))

    def inner(hi, hb):
        return _app("Positive.compare", hi, hb)

    def low(lo, lb):
        return _app("Digit.compare", lo, lb)

    def case_body(lo, hi, lb, hb, tag_value, tag_of_value):
        def body(equality):
            return _lambda(_tag(low(lo, lb)), lambda digit: _transport(
                _CMP, _app("Order.lex", tag_value, low(lo, lb)), outer(lo, hi, lb, hb),
                _symm(outer(lo, hi, lb, hb), _app("Order.lex", tag_value, low(lo, lb)),
                      _app("Positive.outerTag", lo, hi, lb, hb, tag_value, equality)),
                lambda x: _tag(x),
                _app("Order.tagLex", tag_value, low(lo, lb), tag_of_value, digit),
            ))
        return _lambda(_eq(_CMP, inner(hi, hb), tag_value), body)

    def claim(lo, hi, lb, hb):
        return _arrow(_tag(inner(hi, hb)), _arrow(_tag(low(lo, lb)), _tag(outer(lo, hi, lb, hb))))

    def proof(lo, hi, lb, hb):
        motive = _lambda(_tag(inner(hi, hb)), lambda _: _arrow(
            _tag(low(lo, lb)), _tag(outer(lo, hi, lb, hb)),
        ))
        return _lambda(_tag(inner(hi, hb)), lambda value: _app(
            "Order.tag.rec0", inner(hi, hb), motive,
            case_body(lo, hi, lb, hb, _LT, _tag_less(_LT, _refl(_CMP, _LT))),
            case_body(lo, hi, lb, hb, _EQ, _tag_equal(_EQ, _refl(_CMP, _EQ))),
            case_body(lo, hi, lb, hb, _GT, _tag_greater(_GT, _refl(_CMP, _GT))),
            value,
        ))

    target = _theorem(
        "Positive.outerTagOfTag",
        _pi(_D, lambda lo: _pi(_P, lambda hi: _pi(_D, lambda lb: _pi(
            _P, lambda hb: claim(lo, hi, lb, hb),
        )))),
        _lambda(_D, lambda lo: _lambda(_P, lambda hi: _lambda(_D, lambda lb: _lambda(
            _P, lambda hb: proof(lo, hi, lb, hb),
        )))),
    )
    declarations = _provider() + _declarations() + [target]
    _replay(
        tmp_path, _required_declarations(declarations, [target["id"]]), target,
        expected_exit=1, expect="work limit exceeded",
    )
