"""Replay the signed transitivity theorem on the computational comparator.

``lt_trans`` is derived from the checked positive chain: ``Magnitude.ltTrans``
lifts it through the zero/positive shapes and ``lt_trans`` dispatches on the two
``Int`` constructors.  Every target is replayed under normal and strict mode and
must report no assumptions.  A changed conclusion must fail.

The last test feeds the historical universal ``lt_trans`` statement through the
v1 authoring path, so the provider theorem is reached from a legacy proof rather
than only from its own declaration.
"""

import copy
import json
import os
import shutil
import subprocess

import pytest

from logos.foundation_v2.arithmetic import (
    _app, _arrow, _arithmetic_declarations, _lambda, _pi, _required_declarations,
    _theorem,
)
from logos.foundation_v2.arithmetic_compact import _INT
from logos.foundation_v2.arithmetic_computational_signed import (
    _declarations, _int_lt,
)
from logos.foundation_v2.arithmetic_order import _order_declarations
from logos.portable import LogosProofError, verify_artifact
from tests.test_foundation_v2_math import _logic_fixture

_TARGETS = (
    "Magnitude.compareChainZero",
    "Magnitude.compareChainPositive",
    "Positive.compareChain",
    "Magnitude.ltTrans",
    "lt_trans",
)


def _checker():
    return os.environ.get("LOGOS_FOUNDATION_CHECKER") or shutil.which("logos")


def _provider():
    return _logic_fixture() + _arithmetic_declarations() + _order_declarations()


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


def _target(name):
    return {declaration["id"]: declaration for declaration in _declarations()}[name]


@pytest.mark.parametrize("name", _TARGETS)
@pytest.mark.parametrize("strict", [True, False])
def test_signed_target_has_no_assumptions(tmp_path, name, strict):
    declarations = _provider() + _declarations()
    target = _target(name)
    _replay(
        tmp_path, _required_declarations(declarations, [target["id"]]), target,
        strict=strict,
    )


def test_wrong_signed_conclusion_is_rejected(tmp_path):
    """The same proof at ``a < a`` must not check."""
    declarations = _provider() + _declarations()
    original = _target("lt_trans")
    mutated = copy.deepcopy(original)
    a, b, c = ({"tag": "var", "index": index} for index in (2, 1, 0))
    mutated["type"] = _pi(_INT, lambda x: _pi(_INT, lambda y: _pi(_INT, lambda z: _arrow(
        _int_lt(x, y), _arrow(_int_lt(y, z), _int_lt(x, x)),
    ))))
    assert mutated["type"] != original["type"]
    artifact = [item for item in declarations if item["id"] != "lt_trans"] + [mutated]
    _replay(
        tmp_path, _required_declarations(artifact, [mutated["id"]]), mutated,
        expected_exit=1, expect="type mismatch",
    )


def _historical_transitivity():
    """The universal v1 statement and a proof that cites the law once."""
    def bound(index):
        return {"tag": "bound", "index": index}

    def lt(a, b):
        return {"tag": "lt", "left": a, "right": b}

    def implies(a, b):
        return {"tag": "implies", "left": a, "right": b}

    def forall(name, body):
        return {"tag": "forall", "name": name, "sort": "int", "body": body}

    target = forall("a", forall("b", forall("c", implies(
        lt(bound(2), bound(1)), implies(lt(bound(1), bound(0)), lt(bound(2), bound(0))),
    ))))
    proof = {"tag": "core_law", "id": "lt_trans", "args": [bound(2), bound(1), bound(0)]}
    for name in ("c", "b", "a"):
        proof = {"tag": "forall_intro", "name": name, "sort": "int", "body": proof}
    return {
        "format": "logos-proof-v1",
        "theory": "logos-core-v1",
        "declarations": [],
        "custom_axioms": [],
        "lemmas": [],
        "target": target,
        "proof": proof,
    }


def test_historical_transitivity_through_the_authoring_path(tmp_path, monkeypatch):
    checker = _checker()
    if not checker:
        pytest.skip("An installed Logos v2 checker is required")
    monkeypatch.setenv(
        "PATH", os.path.dirname(checker) + os.pathsep + os.environ.get("PATH", ""),
    )
    bundle = _historical_transitivity()
    receipt = verify_artifact(json.dumps(bundle, separators=(",", ":")).encode(), strict=True)
    assert receipt.artifact_sha256

    mutated = copy.deepcopy(bundle)
    mutated["target"]["body"]["body"]["body"]["right"]["right"] = {
        "tag": "lt", "left": {"tag": "bound", "index": 2},
        "right": {"tag": "bound", "index": 2},
    }
    with pytest.raises(LogosProofError):
        verify_artifact(json.dumps(mutated, separators=(",", ":")).encode(), strict=True)
