"""Replay the closed compact arithmetic proofs with the installed checker."""

import json
import os
import shutil
import subprocess

import pytest

from logos.foundation_v2.arithmetic import (
    _INT, _app, _arithmetic_declarations, _arrow, _pi, _required_declarations,
)
from logos.foundation_v2.arithmetic_compact import (
    _MAGNITUDE, _MAGNITUDE_DIFFERENCE, _MAGNITUDE_SUM,
)
from logos.foundation_v2.arithmetic_induction import _eq, _magnitude_induction_declarations
from logos.foundation_v2.arithmetic_ring_laws import _ring_law_declarations
from logos.foundation_v2.arithmetic_ring_laws_signed import _signed_ring_declarations
from tests.test_foundation_v2_math import _logic_fixture


def _artifact(target, extra=()):
    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _magnitude_induction_declarations()
        + _ring_law_declarations() + _signed_ring_declarations() + list(extra), [target],
    )
    for declaration in declarations:
        if declaration["id"] in {"Digit", "Positive", "Magnitude", "Int"}:
            declaration["eliminators"] = [
                eliminator for eliminator in declaration["eliminators"] if eliminator["sort"] == 0
            ]
    return {
        "format": "logos-proof-v2",
        "foundation": "logos-foundation-v1",
        "declarations": declarations,
        "target": target,
    }


def _check(tmp_path, artifact, *, strict):
    checker = os.environ.get("LOGOS_FOUNDATION_CHECKER") or shutil.which("logos")
    if checker is None:
        pytest.skip("An installed Logos v2 checker is required")
    mode = ["--strict"] if strict else []
    return subprocess.run(
        [checker, "check", *mode, "--json", "-"],
        cwd=tmp_path, input=json.dumps(artifact, separators=(",", ":")),
        text=True, capture_output=True, timeout=10,
    )


def _assert_verified(tmp_path, artifact, expected, *, strict):
    assert artifact["declarations"][-1]["type"] == expected
    checked = _check(tmp_path, artifact, strict=strict)
    assert checked.returncode == 0, checked.stderr
    receipt = json.loads(checked.stdout)
    assert receipt["status"] == "verified"
    assert receipt["target"] == artifact["target"]
    assert receipt["type"] == expected
    assert receipt["assumptions"] == []


@pytest.mark.parametrize("strict", [False, True])
def test_compact_magnitude_addition_commutes(tmp_path, strict):
    artifact = _artifact("Magnitude.addComm")
    expected = _pi(_MAGNITUDE, lambda a: _pi(_MAGNITUDE, lambda b: _eq(
        _MAGNITUDE, _app("Magnitude.add", a, b), _app("Magnitude.add", b, a),
    )))
    _assert_verified(tmp_path, artifact, expected, strict=strict)

@pytest.mark.parametrize("strict", [False, True])
def test_compact_magnitude_addition_rejects_a_changed_commutativity_goal(tmp_path, strict):
    artifact = _artifact("Magnitude.addComm")
    artifact["declarations"][-1]["type"] = _pi(_MAGNITUDE, lambda a: _pi(
        _MAGNITUDE, lambda b: _eq(_MAGNITUDE, _app("Magnitude.add", a, b), a),
    ))
    rejected = _check(tmp_path, artifact, strict=strict)
    assert rejected.returncode == 1, rejected.stdout
    receipt = json.loads(rejected.stderr)
    assert receipt["status"] == "error"
    assert "type mismatch" in receipt["error"]


@pytest.mark.parametrize("strict", [False, True])
def test_general_signed_dispatch_commutes_with_a_commutative_sum(tmp_path, strict):
    def expected_with(add, difference):
        premise = _pi(_MAGNITUDE, lambda a: _pi(_MAGNITUDE, lambda b: _eq(
            _MAGNITUDE, _app(add, a, b), _app(add, b, a),
        )))
        result = _pi(_INT, lambda a: _pi(_INT, lambda b: _eq(
            _INT, _app("Int.addGeneralByStrategy", add, difference, a, b),
            _app("Int.addGeneralByStrategy", add, difference, b, a),
        )))
        return _arrow(premise, result)

    expected = _pi(_MAGNITUDE_SUM, lambda add: _pi(
        _MAGNITUDE_DIFFERENCE, lambda difference: expected_with(add, difference),
    ))
    artifact = _artifact("Ring.signedGeneralCommutativity")
    _assert_verified(tmp_path, artifact, expected, strict=strict)


@pytest.mark.parametrize("strict", [False, True])
@pytest.mark.parametrize("target", ["Magnitude.oneMul", "Int.negNonnegativeSuccessor"])
def test_compact_product_prerequisites(tmp_path, target, strict):
    from logos.foundation_v2.arithmetic_addition import _addition_declarations
    from logos.foundation_v2.arithmetic_compact import _magnitude_literal
    from logos.foundation_v2.arithmetic_ring_laws_product import _product_law_declarations
    from logos.foundation_v2.arithmetic_step import _step_declarations

    if target == "Magnitude.oneMul":
        expected = _pi(_MAGNITUDE, lambda m: _eq(
            _MAGNITUDE, _app("Magnitude.mul", _magnitude_literal(1), m), m,
        ))
    else:
        expected = _pi(_MAGNITUDE, lambda m: _eq(
            _INT, _app("Int.neg", _app("Int.nonneg", _app("Magnitude.succ", m))), _app("Int.negSucc", m),
        ))
    artifact = _artifact(target, _addition_declarations() + _step_declarations() + _product_law_declarations())
    _assert_verified(tmp_path, artifact, expected, strict=strict)
