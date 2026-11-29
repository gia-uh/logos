"""Checks for the native non-negative addition sign lemma.

The exact theorem is checked at its concrete ``Int.add`` type and registered,
so ``add_nonneg`` is available to the legacy translator.  The tests pin that
theorem, the abstract unsigned-sum lemma it is built from, the indexed
right-addend view it consumes, and the strict mutant the ``0 + 0`` instance
refuses.
"""

import copy
import json
import os
import shutil
import subprocess

import pytest

from logos.core_laws import LAWS
from logos.foundation_v2.arithmetic import (
    _INT, _app, _arithmetic_declarations, _global, _lambda, _pi,
    _required_declarations, _theorem,
)
from logos.foundation_v2.arithmetic_addition import (
    _add_nonneg, _add_nonneg_for, _addition_declarations, _le_zero,
    _positive_addend_declarations,
)
from logos.foundation_v2.arithmetic_compact import _int_literal
from logos.foundation_v2.arithmetic_division import _division_declarations
from logos.foundation_v2.arithmetic_multiplication import _multiplication_declarations
from logos.foundation_v2.arithmetic_order import _order_declarations


def _checker():
    return os.environ.get("LOGOS_FOUNDATION_CHECKER") or shutil.which("logos")


def _replay(tmp_path, declarations, target, *, strict=True):
    checker = _checker()
    if not checker:
        pytest.skip("An installed Logos v2 checker is required")
    artifact = {
        "format": "logos-proof-v2",
        "foundation": "logos-foundation-v1",
        "declarations": declarations + [target],
        "target": target["id"],
    }
    return subprocess.run(
        [checker, "check", "--json", *(["--strict"] if strict else []), "-"],
        input=json.dumps(artifact, separators=(",", ":")),
        cwd=tmp_path, text=True, capture_output=True, timeout=120,
    )


def _prelude(*roots):
    return _required_declarations(
        _arithmetic_declarations() + _order_declarations()
        + _division_declarations() + _multiplication_declarations()
        + _addition_declarations(),
        roots,
    )


def _expected_type():
    def claim(a, b):
        return _pi(_le_zero(a), lambda _: _pi(
            _le_zero(b), lambda _: _le_zero(_app("Int.add", a, b)),
        ))

    return _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b)))


def _strict_mutant():
    def claim(a, b):
        return _pi(_le_zero(a), lambda _: _pi(
            _le_zero(b), lambda _: _app(
                "Int.lt", _int_literal(0), _app("Int.add", a, b),
            ),
        ))

    return _theorem(
        "Test.addStrictMutant",
        _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _add_nonneg()["body"],
    )


def test_the_lemma_is_checked_for_an_abstract_unsigned_sum(tmp_path):
    declarations = _prelude("add_nonneg_for")
    target = declarations[-1]
    assert target["id"] == "add_nonneg_for"
    assert target == _add_nonneg_for()
    assert "Int.classifyNonnegativeAddend" in json.dumps(target)
    for strict in (False, True):
        result = _replay(tmp_path, declarations[:-1], target, strict=strict)
        assert result.returncode == 0, result.stderr
        receipt = json.loads(result.stdout)
        assert receipt["status"] == "verified"
        assert receipt["assumptions"] == []


@pytest.mark.parametrize("strict", [False, True])
def test_the_exact_legacy_law_checks(tmp_path, strict):
    declarations = _prelude("add_nonneg")
    target = declarations[-1]
    assert target["id"] == "add_nonneg"
    assert target == _add_nonneg()
    assert target["type"] == _expected_type()
    result = _replay(tmp_path, declarations[:-1], target, strict=strict)
    assert result.returncode == 0, result.stderr
    receipt = json.loads(result.stdout)
    assert receipt["protocol_version"] == 2
    assert receipt["status"] == "verified"
    assert receipt["target"] == "add_nonneg"
    assert receipt["type"] == target["type"]
    assert receipt["assumptions"] == []


def test_the_type_is_the_stated_law_without_a_new_axiom():
    assert _add_nonneg()["type"] == _expected_type()
    # The provider is checked arithmetic, not a schema added to the published
    # core-law inventory that the installed checker would have to know.
    assert "add_nonneg" not in LAWS


def test_the_exact_legacy_law_is_registered():
    from logos.foundation_v2.legacy_math import _legacy_translator, _registry, require

    registered = [declaration["id"] for declaration in _registry()]
    for name in ("Int.addGeneralBy", "Int.addWithCaseBy", "Int.addBy",
                 "add_nonneg_for", "add_nonneg"):
        assert registered.count(name) == 1
    translator = _legacy_translator()
    head = require(translator, "add_nonneg")
    assert head["id"] == "add_nonneg"
    assert translator.declarations["add_nonneg"]["kind"] == "theorem"
    assert translator.declarations["add_nonneg"]["type"] == _add_nonneg()["type"]


def test_the_strict_mutant_is_refused(tmp_path):
    declarations = _prelude("add_nonneg", "Int.lt", "Order.empty")
    mutant = _strict_mutant()
    result = _replay(tmp_path, declarations[:-1], mutant)
    assert result.returncode != 0
    assert "type mismatch" in (result.stdout or result.stderr)


def test_zero_plus_zero_is_not_positive(tmp_path):
    declarations = _prelude("Int.add", "Int.lt", "Order.empty")
    strict = _app(
        "Int.lt", _int_literal(0), _app("Int.add", _int_literal(0), _int_literal(0)),
    )
    target = _theorem(
        "Test.zeroZeroNotPositive",
        _pi(strict, lambda _: _global("Order.empty")),
        _lambda(strict, lambda proof: proof),
    )
    result = _replay(tmp_path, declarations, target)
    assert result.returncode == 0, result.stderr
    receipt = json.loads(result.stdout)
    assert receipt["status"] == "verified"
    assert receipt["assumptions"] == []


def _positive_prelude(*roots):
    return _required_declarations(
        _arithmetic_declarations() + _order_declarations()
        + _division_declarations() + _multiplication_declarations()
        + _addition_declarations()
        + _positive_addend_declarations(1)
        + _positive_addend_declarations(2)
        + _positive_addend_declarations(38)
        + _positive_addend_declarations(64),
        roots,
    )


@pytest.mark.parametrize("value", [1, 2, 38, 64])
@pytest.mark.parametrize("strict", [False, True])
def test_positive_literal_addend_law_checks(tmp_path, value, strict):
    target = _positive_addend_declarations(value)[-1]
    declarations = _positive_prelude(target["id"])
    assert declarations[-1] == target
    result = _replay(tmp_path, declarations[:-1], target, strict=strict)
    assert result.returncode == 0, result.stderr
    receipt = json.loads(result.stdout)
    assert receipt["status"] == "verified"
    assert receipt["assumptions"] == []


def test_positive_literal_law_rejects_a_changed_offset(tmp_path):
    target = copy.deepcopy(_positive_addend_declarations(38)[-1])
    target["type"] = _pi(_INT, lambda a: _pi(
        _le_zero(a), lambda _: _app("Int.lt", _int_literal(0), a),
    ))
    declarations = _positive_prelude(target["id"])
    others = [item for item in declarations if item["id"] != target["id"]]
    result = _replay(tmp_path, others, target, strict=True)
    assert result.returncode != 0


def test_positive_literal_law_is_not_a_published_core_law():
    for value in (1, 38, 64):
        assert _positive_addend_declarations(value)[-1]["id"] not in LAWS


@pytest.mark.parametrize("name", ["joinDigitPositive", "joinDigitSuccPositive"])
def test_positive_digit_helpers_check(tmp_path, name):
    declarations = _positive_prelude(name)
    target = next(item for item in declarations if item["id"] == name)
    assert _replay(tmp_path, [item for item in declarations if item["id"] != name], target).returncode == 0
