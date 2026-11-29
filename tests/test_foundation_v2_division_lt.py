"""Checks for the ground-divisor strict division law used by frozen row 63.

The archived adapt loop divides its variant by the ground radix-8 divisor 35.
The law is stated at the exact computational ``Int.div`` and ``Int.lt`` with
the same guard literals as the archived core-law application.  Its proof is the
radix-length argument: one digit step appends one low digit, and the first digit
of a positive numerator already gives quotient zero.
"""

import copy
import json
import os
import shutil
import subprocess

import pytest

from logos.foundation_v2.arithmetic import (
    _INT, _app, _arithmetic_declarations, _pi, _required_declarations,
)
from logos.foundation_v2.arithmetic_compact import _int_literal
from logos.foundation_v2.arithmetic_division import _division_declarations
from logos.foundation_v2.arithmetic_order import (
    _literal_lt_weaken_declarations, _order_declarations,
)
from logos.foundation_v2.logic import Logic


def _checker():
    return os.environ.get("LOGOS_FOUNDATION_CHECKER") or shutil.which("logos")


def _logic_prelude():
    """The equality family and eliminator the raw kernel artifacts reference."""

    declarations = []
    logic = Logic(declarations.append)
    family = logic.equality(0)
    logic.eliminate(family, 0)
    return declarations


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
        cwd=tmp_path, text=True, capture_output=True, timeout=180,
    )


def _registry():
    return (
        _arithmetic_declarations() + _order_declarations() + _division_declarations()
    )


def _target():
    return _division_declarations()[-1]


def _ground_division_type(divisor=35):
    denominator = _int_literal(divisor)
    return _pi(_INT, lambda a: _pi(
        _app("Int.lt", _int_literal(0), a), lambda _: _pi(
            _app("Int.lt", _int_literal(1), denominator),
            lambda _: _app("Int.lt", _app("Int.div", a, denominator), a),
        ),
    ))


def test_ground_division_law_checks_in_both_modes(tmp_path):
    for strict in (False, True):
        target = _target()
        registry = _registry()
        declarations = _logic_prelude() + _required_declarations(registry, [target["id"]])
        assert declarations[-1]["id"] == target["id"]
        result = _replay(tmp_path, declarations[:-1], target, strict=strict)
        assert result.returncode == 0, result.stderr
        receipt = json.loads(result.stdout)
        assert receipt["status"] == "verified"
        assert receipt["assumptions"] == []


def test_ground_division_law_has_the_archived_literals():
    target = _target()
    assert target["type"] == _ground_division_type(35)
    text = json.dumps(target["type"], separators=(",", ":"))
    assert '"id":"Int.div"' in text
    assert '"id":"Int.lt"' in text


def test_mutated_ground_division_target_is_refused(tmp_path):
    # a // 1 < a cannot reuse the checked a // 35 < a body.
    target = copy.deepcopy(_target())
    target["type"] = _ground_division_type(1)
    registry = _registry()
    declarations = _logic_prelude() + _required_declarations(registry, [target["id"]])
    others = [item for item in declarations if item["id"] != target["id"]]
    result = _replay(tmp_path, others, target, strict=True)
    assert result.returncode != 0


def test_ground_division_law_needs_the_archived_guard(tmp_path):
    # Dropping the 1 < 35 premise from the theorem type leaves the body
    # proving a strictly stronger guarded implication.
    target = copy.deepcopy(_target())
    denominator = _int_literal(35)
    target["type"] = _pi(_INT, lambda a: _pi(
        _app("Int.lt", _int_literal(0), a),
        lambda _: _app("Int.lt", _app("Int.div", a, denominator), a),
    ))
    registry = _registry()
    declarations = _logic_prelude() + _required_declarations(registry, [target["id"]])
    others = [item for item in declarations if item["id"] != target["id"]]
    result = _replay(tmp_path, others, target, strict=True)
    assert result.returncode != 0


def test_literal_weaken_law_checks_in_both_modes(tmp_path):
    for strict in (False, True):
        target = _literal_lt_weaken_declarations(455)[0]
        registry = _arithmetic_declarations() + _order_declarations() + [target]
        declarations = _logic_prelude() + _required_declarations(registry, [target["id"]])
        assert declarations[-1]["id"] == target["id"]
        result = _replay(tmp_path, declarations[:-1], target, strict=strict)
        assert result.returncode == 0, result.stderr
        receipt = json.loads(result.stdout)
        assert receipt["status"] == "verified"
        assert receipt["assumptions"] == []


def test_literal_weaken_law_requires_its_literal(tmp_path):
    # The body proves 455 < a -> 0 < a; 0 < a -> 0 < a would not need it.
    target = copy.deepcopy(_literal_lt_weaken_declarations(455)[0])
    target["type"] = _pi(_INT, lambda a: _pi(
        _app("Int.lt", _int_literal(0), a),
        lambda _: _app("Int.lt", _int_literal(0), a),
    ))
    registry = _arithmetic_declarations() + _order_declarations() + [target]
    declarations = _logic_prelude() + _required_declarations(registry, [target["id"]])
    others = [item for item in declarations if item["id"] != target["id"]]
    result = _replay(tmp_path, others, target, strict=True)
    assert result.returncode != 0
