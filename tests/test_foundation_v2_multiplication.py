"""Checks for the native product sign lemma.

The exact legacy theorem is checked at its concrete ``Int.mul`` type and
registered, so ``mul_nonneg`` is available to the legacy translator.  The
tests pin that law, the abstract unsigned-product lemma it is built from and
the strict mutant that the ``0 * 1`` instance refuses.
"""

import json
import os
import shutil
import subprocess

import pytest

from logos.core_laws import law_statement
from logos.expr import Implies, Le, Lit, Mul, Var
from logos.helpers import structural_eq
from logos.foundation_v2.arithmetic import (
    _INT, _app, _arithmetic_declarations, _global, _lambda, _pi,
    _required_declarations, _theorem,
)
from logos.foundation_v2.arithmetic_compact import _int_literal
from logos.foundation_v2.arithmetic_division import _division_declarations
from logos.foundation_v2.arithmetic_order import _order_declarations
from logos.foundation_v2.arithmetic_multiplication import (
    _le_zero, _mul_nonneg, _mul_nonneg_for, _multiplication_declarations,
)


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
        + _division_declarations() + _multiplication_declarations(),
        roots,
    )


def _expected_type():
    def claim(a, b):
        return _pi(_le_zero(a), lambda _: _pi(
            _le_zero(b), lambda _: _le_zero(_app("Int.mul", a, b)),
        ))

    return _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b)))


def _strict_mutant():
    def claim(a, b):
        return _pi(_le_zero(a), lambda _: _pi(
            _le_zero(b), lambda _: _app(
                "Int.lt", _int_literal(0), _app("Int.mul", a, b),
            ),
        ))

    return _theorem(
        "Test.mulStrictMutant",
        _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _mul_nonneg()["body"],
    )


def test_the_lemma_is_checked_for_an_abstract_unsigned_product(tmp_path):
    declarations = _prelude("mul_nonneg_for")
    target = declarations[-1]
    assert target["id"] == "mul_nonneg_for"
    assert target == _mul_nonneg_for()
    for strict in (False, True):
        result = _replay(tmp_path, declarations[:-1], target, strict=strict)
        assert result.returncode == 0, result.stderr
        receipt = json.loads(result.stdout)
        assert receipt["status"] == "verified"
        assert receipt["assumptions"] == []


@pytest.mark.parametrize("strict", [False, True])
def test_the_exact_legacy_law_checks(tmp_path, strict):
    declarations = _prelude("mul_nonneg")
    target = declarations[-1]
    assert target["id"] == "mul_nonneg"
    assert target == _mul_nonneg()
    assert target["type"] == _expected_type()
    result = _replay(tmp_path, declarations[:-1], target, strict=strict)
    assert result.returncode == 0, result.stderr
    receipt = json.loads(result.stdout)
    assert receipt["protocol_version"] == 2
    assert receipt["status"] == "verified"
    assert receipt["target"] == "mul_nonneg"
    assert receipt["type"] == target["type"]
    assert receipt["assumptions"] == []


def test_the_type_closes_the_core_law_statement():
    a, b = Var("a", int), Var("b", int)
    assert structural_eq(law_statement("mul_nonneg", (a, b)), Implies(
        Le(Lit(0), a), Implies(Le(Lit(0), b), Le(Lit(0), Mul(a, b))),
    ))
    assert _mul_nonneg()["type"] == _expected_type()


def test_the_exact_legacy_law_is_registered():
    from logos.foundation_v2.legacy_math import _legacy_translator, _registry, require

    registered = [declaration["id"] for declaration in _registry()]
    assert registered.count("mul_nonneg") == 1
    assert registered.count("mul_nonneg_for") == 1
    translator = _legacy_translator()
    head = require(translator, "mul_nonneg")
    assert head["id"] == "mul_nonneg"
    assert translator.declarations["mul_nonneg"]["kind"] == "theorem"
    assert translator.declarations["mul_nonneg"]["type"] == _mul_nonneg()["type"]


def test_the_strict_mutant_is_refused(tmp_path):
    declarations = _prelude("mul_nonneg", "Int.lt", "Order.empty")
    mutant = _strict_mutant()
    result = _replay(tmp_path, declarations[:-1], mutant)
    assert result.returncode != 0
    assert "type mismatch" in (result.stdout or result.stderr)


def test_zero_times_one_is_not_positive(tmp_path):
    declarations = _prelude("Int.mul", "Int.lt", "Order.empty")
    strict = _app(
        "Int.lt", _int_literal(0), _app("Int.mul", _int_literal(0), _int_literal(1)),
    )
    target = _theorem(
        "Test.zeroOneNotPositive",
        _pi(strict, lambda _: _global("Order.empty")),
        _lambda(strict, lambda proof: proof),
    )
    result = _replay(tmp_path, declarations, target)
    assert result.returncode == 0, result.stderr
    receipt = json.loads(result.stdout)
    assert receipt["status"] == "verified"
    assert receipt["assumptions"] == []
