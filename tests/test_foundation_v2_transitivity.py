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
from logos.foundation_v2.arithmetic_computational_transitivity import (
    _D, _P, _classify, _declarations, _tag,
)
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


def _outer_tag_target():
    """The same target the kernel once reported as over budget.

    The type is unchanged: the two comparison tags of the components imply the
    tag of the composed comparison. It is inhabited without touching them; see
    the two tests below.
    """
    from logos.foundation_v2.arithmetic import _app, _arrow, _lambda, _pi, _theorem

    def outer(lo, hi, lb, hb):
        return _app("Positive.compare", _app("Positive.more", lo, hi), _app("Positive.more", lb, hb))

    def claim(lo, hi, lb, hb):
        return _arrow(
            _tag(_app("Positive.compare", hi, hb)),
            _arrow(_tag(_app("Digit.compare", lo, lb)), _tag(outer(lo, hi, lb, hb))),
        )

    def proof(lo, hi, lb, hb):
        return _lambda(_tag(_app("Positive.compare", hi, hb)), lambda _: _lambda(
            _tag(_app("Digit.compare", lo, lb)),
            lambda _: _app("Order.classify", outer(lo, hi, lb, hb)),
        ))

    return _theorem(
        "Positive.outerTagOfTag",
        _pi(_D, lambda lo: _pi(_P, lambda hi: _pi(_D, lambda lb: _pi(
            _P, lambda hb: claim(lo, hi, lb, hb),
        )))),
        _lambda(_D, lambda lo: _lambda(_P, lambda hi: _lambda(_D, lambda lb: _lambda(
            _P, lambda hb: proof(lo, hi, lb, hb),
        )))),
    )


def test_outer_tag_target_is_classification(tmp_path):
    """The composed tag is inhabited by classifying the result itself.

    The nested tag-recursion encoding of this same target measured 419,789 work
    units and hit the 250,000 cap. That is a cost of that encoding, not of the
    proposition: ``Order.classify`` produces the tag for every comparison in
    three-branch elimination, so the target is cheap. Classification is all this
    proves; it says nothing about transitivity.
    """
    target = _outer_tag_target()
    declarations = _provider() + _declarations() + [target]
    receipt = _replay(
        tmp_path, _required_declarations(declarations, [target["id"]]), target,
        strict=True,
    )
    assert receipt is not None


def test_wrong_classification_branch_is_rejected(tmp_path):
    """Swapping the ``less`` branch for ``tag.greater`` must not check.

    This is the mutant the review rejected: the target is easy only when the
    elimination returns the matching constructor.
    """
    target = _outer_tag_target()
    declarations = [d for d in _declarations() if d["id"] != "Order.classify"]
    declarations = _provider() + declarations + [_classify("Order.tag.greater"), target]
    _replay(
        tmp_path, _required_declarations(declarations, [target["id"]]), target,
        expected_exit=1, expect="type mismatch",
    )
