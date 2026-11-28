"""Replay the closed compact arithmetic proofs with the installed checker."""

import json
import os
import shutil
import subprocess

import pytest

from logos.foundation_v2.arithmetic import _app, _arithmetic_declarations, _pi, _required_declarations
from logos.foundation_v2.arithmetic_compact import _MAGNITUDE
from logos.foundation_v2.arithmetic_induction import _eq, _magnitude_induction_declarations
from logos.foundation_v2.arithmetic_ring_laws import _ring_law_declarations
from tests.test_foundation_v2_math import _logic_fixture


def _magnitude_commutativity_artifact():
    target = "Magnitude.addComm"
    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _magnitude_induction_declarations()
        + _ring_law_declarations(), [target],
    )
    for declaration in declarations:
        if declaration["id"] in {"Digit", "Positive", "Magnitude"}:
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


@pytest.mark.parametrize("strict", [False, True])
def test_compact_magnitude_addition_commutes(tmp_path, strict):
    artifact = _magnitude_commutativity_artifact()
    expected = _pi(_MAGNITUDE, lambda a: _pi(_MAGNITUDE, lambda b: _eq(
        _MAGNITUDE, _app("Magnitude.add", a, b), _app("Magnitude.add", b, a),
    )))
    assert artifact["declarations"][-1]["type"] == expected
    checked = _check(tmp_path, artifact, strict=strict)
    assert checked.returncode == 0, checked.stderr
    receipt = json.loads(checked.stdout)
    assert receipt["status"] == "verified"
    assert receipt["target"] == artifact["target"]
    assert receipt["type"] == expected
    assert receipt["assumptions"] == []


@pytest.mark.parametrize("strict", [False, True])
def test_compact_magnitude_addition_rejects_a_changed_commutativity_goal(tmp_path, strict):
    artifact = _magnitude_commutativity_artifact()
    artifact["declarations"][-1]["type"] = _pi(_MAGNITUDE, lambda a: _pi(
        _MAGNITUDE, lambda b: _eq(_MAGNITUDE, _app("Magnitude.add", a, b), a),
    ))
    rejected = _check(tmp_path, artifact, strict=strict)
    assert rejected.returncode == 1, rejected.stdout
    receipt = json.loads(rejected.stderr)
    assert receipt["status"] == "error"
    assert "type mismatch" in receipt["error"]
