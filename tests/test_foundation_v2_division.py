"""Checks for the native floor-division sign lemma.

The exact legacy theorem is checked at its concrete ``Int.div`` type and
registered, so ``div_nonneg`` is available to the legacy translator.  The
tests pin that law, the abstract unsigned-division lemma it is built from,
the Python floor-division semantics, and the ``-1 // 2`` control that
falsifies the weakened guard.
"""

import json
import os
import shutil
import subprocess

import pytest

from logos.foundation_v2.arithmetic import (
    _INT, _app, _arithmetic_declarations, _global, _inductive, _lambda, _pi,
    _required_declarations, _theorem,
)
from logos.foundation_v2.arithmetic_compact import _int_literal
from logos.foundation_v2.arithmetic_division import (
    _div_nonneg, _div_nonneg_for, _division_declarations, _le_zero, _lt_zero,
)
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
    result = subprocess.run(
        [checker, "check", "--json", *(["--strict"] if strict else []), "-"],
        input=json.dumps(artifact, separators=(",", ":")),
        cwd=tmp_path, text=True, capture_output=True, timeout=20,
    )
    assert result.returncode == 0, result.stderr
    receipt = json.loads(result.stdout)
    assert receipt["protocol_version"] == 2
    assert receipt["status"] == "verified"
    assert receipt["target"] == target["id"]
    assert receipt["type"] == target["type"]
    assert receipt["assumptions"] == []
    return receipt


def _prelude(*roots):
    return _required_declarations(
        _arithmetic_declarations() + _order_declarations() + _division_declarations(),
        roots,
    )


def test_the_sign_lemma_is_checked_for_an_abstract_unsigned_division(tmp_path):
    declarations = _prelude("div_nonneg_for")
    target = declarations[-1]
    assert target["id"] == "div_nonneg_for"
    assert target == _div_nonneg_for()
    _replay(tmp_path, declarations[:-1], target)


def _literal_equality():
    variable = {"tag": "var", "index": 0}
    return _inductive(
        "Test.intEq", [("Test.refl", (_INT,), (variable, variable))],
        indices=(_INT, _INT),
    )


def _literal_quotient_declarations():
    equality = _literal_equality()
    return _required_declarations(
        [*_arithmetic_declarations(), equality], ["Int.div", "Test.intEq"],
    )


@pytest.mark.parametrize("a, b", [
    (0, 3), (0, -3), (1, 2), (-1, 2), (1, -2), (-1, -2),
    (7, 3), (-7, 3), (7, -3), (-7, -3),
    (6, 3), (-6, 3), (6, -3), (-6, -3),
    (169, 7), (-101, 19),
])
def test_signed_quotient_matches_python_floor_division(tmp_path, a, b):
    result = _int_literal(a // b)
    _replay(
        tmp_path, _literal_quotient_declarations(),
        _theorem(
            "Test.result",
            _app("Test.intEq", _app("Int.div", _int_literal(a), _int_literal(b)), result),
            _app("Test.refl", result),
        ),
    )


@pytest.mark.parametrize("a", [0, 1, -1, 7, -7])
def test_zero_divisor_is_the_compact_zero(tmp_path, a):
    zero = _int_literal(0)
    _replay(
        tmp_path, _literal_quotient_declarations(),
        _theorem(
            "Test.result",
            _app("Test.intEq", _app("Int.div", _int_literal(a), zero), zero),
            _app("Test.refl", zero),
        ),
    )


def _order_prelude():
    return _required_declarations(
        _arithmetic_declarations() + _order_declarations(),
        ["Int.lt", "Int.le", "Int.div", "Order.empty"],
    )


def test_the_zero_guard_is_empty(tmp_path):
    empty = _global("Order.empty")
    target = _theorem(
        "Test.zeroGuardEmpty",
        _pi(_lt_zero(_int_literal(0)), lambda _: empty),
        _lambda(_lt_zero(_int_literal(0)), lambda proof: proof),
    )
    _replay(tmp_path, _order_prelude(), target)


def test_the_weakened_guard_is_refuted_by_minus_one_half(tmp_path):
    empty = _global("Order.empty")
    half = _app("Int.div", _int_literal(-1), _int_literal(2))
    target = _theorem(
        "Test.weakenedGuardCounterexample",
        _pi(_lt_zero(_int_literal(2)), lambda _: _pi(
            _le_zero(half), lambda proof: empty,
        )),
        _lambda(_lt_zero(_int_literal(2)), lambda _: _lambda(
            _le_zero(half), lambda proof: proof,
        )),
    )
    _replay(tmp_path, _order_prelude(), target)


def test_a_positive_numerator_over_a_negative_divisor_is_negative(tmp_path):
    empty = _global("Order.empty")
    mixed = _app("Int.div", _int_literal(1), _int_literal(-2))
    target = _theorem(
        "Test.mixedSignCounterexample",
        _pi(_le_zero(mixed), lambda proof: empty),
        _lambda(_le_zero(mixed), lambda proof: proof),
    )
    _replay(tmp_path, _order_prelude(), target)


def _original_guarded_type():
    """The legacy statement written here, independently of the provider."""
    zero = _int_literal(0)
    return _pi(_INT, lambda a: _pi(_INT, lambda b: _pi(
        _app("Int.le", zero, a), lambda _: _pi(
            _app("Int.lt", zero, b), lambda _: _app(
                "Int.le", zero, _app("Int.div", a, b),
            ),
        ),
    )))


def _rejects(tmp_path, declarations, target, *, strict):
    checker = _checker()
    if not checker:
        pytest.skip("An installed Logos v2 checker is required")
    artifact = {
        "format": "logos-proof-v2",
        "foundation": "logos-foundation-v1",
        "declarations": declarations + [target],
        "target": target["id"],
    }
    result = subprocess.run(
        [checker, "check", "--json", *(["--strict"] if strict else []), "-"],
        input=json.dumps(artifact, separators=(",", ":")),
        cwd=tmp_path, text=True, capture_output=True, timeout=20,
    )
    assert result.returncode != 0, result.stdout
    assert "type mismatch" in (result.stderr or result.stdout)
    return result


@pytest.mark.parametrize("strict", [False, True])
def test_the_registered_law_keeps_the_original_guarded_type(tmp_path, strict):
    declarations = _prelude("div_nonneg")
    target = declarations[-1]
    receipt = _replay(tmp_path, declarations[:-1], target, strict=strict)
    # Both guards, in order: 0 <= a, then 0 < b.
    assert receipt["type"] == _original_guarded_type()


def test_a_missing_target_is_rejected(tmp_path):
    declarations = _prelude("div_nonneg")
    checker = _checker()
    if not checker:
        pytest.skip("An installed Logos v2 checker is required")
    artifact = {
        "format": "logos-proof-v2",
        "foundation": "logos-foundation-v1",
        "declarations": declarations[:-1],
        "target": "div_nonneg",
    }
    result = subprocess.run(
        [checker, "check", "--json", "-"],
        input=json.dumps(artifact, separators=(",", ":")),
        cwd=tmp_path, text=True, capture_output=True, timeout=20,
    )
    assert result.returncode != 0
    assert "unknown target" in (result.stderr or result.stdout)


@pytest.mark.parametrize("strict", [False, True])
def test_a_changed_conclusion_is_rejected(tmp_path, strict):
    declarations = _prelude("div_nonneg")
    target = declarations[-1]
    zero = _int_literal(0)
    poisoned = dict(target)
    poisoned["type"] = _pi(_INT, lambda a: _pi(_INT, lambda b: _pi(
        _app("Int.le", zero, a), lambda _: _pi(
            _app("Int.lt", zero, b), lambda _: _app(
                "Int.lt", zero, _app("Int.div", a, b),
            ),
        ),
    )))
    _rejects(tmp_path, declarations[:-1], poisoned, strict=strict)


@pytest.mark.parametrize("strict", [False, True])
def test_a_wrong_witness_is_rejected(tmp_path, strict):
    declarations = _prelude("div_nonneg")
    target = declarations[-1]
    poisoned = dict(target)
    # The body returns the first-guard hypothesis instead of the quotient bound.
    poisoned["body"] = _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
        _le_zero(a), lambda nonnegative: _lambda(
            _lt_zero(b), lambda _: nonnegative,
        ),
    )))
    _rejects(tmp_path, declarations[:-1], poisoned, strict=strict)


@pytest.mark.parametrize("strict", [False, True])
def test_the_exact_legacy_law_checks(tmp_path, strict):
    declarations = _prelude("div_nonneg")
    target = declarations[-1]
    assert target["id"] == "div_nonneg"
    assert target == _div_nonneg()
    _replay(tmp_path, declarations[:-1], target, strict=strict)


def test_the_exact_legacy_law_is_registered():
    from logos.foundation_v2.legacy_math import _registry

    registered = [declaration["id"] for declaration in _registry()]
    assert registered.count("div_nonneg") == 1
    assert "div_nonneg" in registered
