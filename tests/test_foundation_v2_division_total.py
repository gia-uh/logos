"""Checks for the total non-negative division sign law.

The compact wire ``Int.div`` is total and maps a zero denominator magnitude to
zero.  Its quotient sign is therefore non-negative for every non-negative
divisor, including zero; the guarded ``div_nonneg`` law stays available for
source paths that must prove the divisor is non-zero.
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
from logos.foundation_v2.arithmetic_division import _division_declarations
from logos.foundation_v2.arithmetic_order import _order_declarations
from logos.foundation_v2.logic import Logic


def _checker():
    return os.environ.get("LOGOS_FOUNDATION_CHECKER") or shutil.which("logos")


def _logic_prelude():
    declarations = []
    logic = Logic(declarations.append)
    family = logic.equality(0)
    logic.eliminate(family, 0)
    return declarations


def _registry():
    return (
        _arithmetic_declarations() + _order_declarations() + _division_declarations()
    )


def _target():
    return next(
        declaration for declaration in _division_declarations()
        if declaration["id"] == "div_nonneg_total"
    )


def _total_type(strict=False):
    from logos.foundation_v2.arithmetic_division import _le_zero, _lt_zero

    def claim(a, b):
        divisor = _lt_zero(b) if strict else _le_zero(b)
        return _pi(_le_zero(a), lambda _: _pi(
            divisor, lambda _: _le_zero(_app("Int.div", a, b)),
        ))

    return _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b)))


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


def test_total_division_law_checks_in_both_modes(tmp_path):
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


def test_total_division_law_has_the_nonnegative_divisor_type():
    target = _target()
    assert target["type"] == _total_type(False)
    text = json.dumps(target["type"], separators=(",", ":"))
    assert '"id":"Int.div"' in text
    assert '"id":"Int.le"' in text
    assert '"id":"Int.lt"' not in text


def test_total_division_law_does_not_replace_the_strict_law():
    identifiers = {declaration["id"] for declaration in _division_declarations()}
    assert "div_nonneg" in identifiers
    assert "div_nonneg_total" in identifiers


def test_total_division_law_cannot_reuse_a_strict_divisor_target(tmp_path):
    # The body proves the weaker 0 <= b hypothesis; a 0 < b target is refused.
    target = copy.deepcopy(_target())
    target["type"] = _total_type(True)
    registry = _registry()
    declarations = _logic_prelude() + _required_declarations(registry, [target["id"]])
    others = [item for item in declarations if item["id"] != target["id"]]
    result = _replay(tmp_path, others, target, strict=True)
    assert result.returncode != 0
