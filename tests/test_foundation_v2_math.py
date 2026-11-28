"""Replay v2 mathematical definitions with an installed native checker."""

import json
import os
import shutil
import subprocess

import pytest

from logos.foundation_v2.arithmetic import (
    _INT, _app, _arithmetic_declarations, _inductive, _int_literal, _theorem,
)
from logos.foundation_v2.sequence import _seq_literal, _sequence_declarations


def _replay(tmp_path, declarations, target):
    checker = os.environ.get("LOGOS_FOUNDATION_CHECKER") or shutil.which("logos")
    if not checker:
        pytest.skip("An installed Logos v2 checker is required")
    artifact = {
        "format": "logos-proof-v2",
        "foundation": "logos-foundation-v1",
        "declarations": declarations + [target],
        "target": target["id"],
    }
    result = subprocess.run(
        [checker, "check", "--strict", "--json", "-"],
        input=json.dumps(artifact, separators=(",", ":")),
        cwd=tmp_path, text=True, capture_output=True, timeout=10,
    )
    assert result.returncode == 0, result.stderr
    receipt = json.loads(result.stdout)
    assert receipt["protocol_version"] == 2
    assert receipt["status"] == "verified"
    assert receipt["target"] == target["id"]
    assert receipt["type"] == target["type"]
    assert receipt["assumptions"] == []


def _int_conversion(tmp_path, declarations, expression, expected):
    variable = {"tag": "var", "index": 0}
    equality = _inductive(
        "Test.intEq", [("Test.refl", (), (variable, variable))],
        indices=(_INT, _INT),
    )
    # One constructor field supplies the common value of both indices.
    equality["constructors"][0]["fields"] = [_INT]
    value = _int_literal(expected)
    _replay(
        tmp_path, declarations + [equality],
        _theorem(
            "Test.result", _app("Test.intEq", expression, value),
            _app("Test.refl", value),
        ),
    )


@pytest.mark.parametrize("a,b", [(7, 3), (-7, 3), (7, -3), (-7, -3), (6, -3), (-6, 3), (0, -3), (1, -3)])
def test_floor_division(tmp_path, a, b):
    _int_conversion(
        tmp_path, _arithmetic_declarations(),
        _app("Int.div", _int_literal(a), _int_literal(b)), a // b,
    )


@pytest.mark.parametrize("operation", ["Int.add", "Int.sub", "Int.mul"])
@pytest.mark.parametrize("a,b", [(2, 3), (-2, 3), (2, -3), (-2, -3), (0, -3)])
def test_signed_arithmetic(tmp_path, operation, a, b):
    expected = {"Int.add": a + b, "Int.sub": a - b, "Int.mul": a * b}
    _int_conversion(
        tmp_path, _arithmetic_declarations(),
        _app(operation, _int_literal(a), _int_literal(b)), expected[operation],
    )


@pytest.mark.parametrize("index,expected", [(0, -2), (1, 3), (2, 0), (-1, 0)])
def test_sequence_read(tmp_path, index, expected):
    _int_conversion(
        tmp_path, _arithmetic_declarations() + _sequence_declarations(),
        _app("Seq.nth", _seq_literal([-2, 3]), _int_literal(index)), expected,
    )


def test_sequence_length(tmp_path):
    _int_conversion(
        tmp_path, _arithmetic_declarations() + _sequence_declarations(),
        _app("Seq.len", _seq_literal([-2, 3])), 2,
    )
