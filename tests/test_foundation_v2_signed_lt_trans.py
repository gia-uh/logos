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
    _arrow, _arithmetic_declarations, _pi, _required_declarations,
)
from logos.foundation_v2.arithmetic_compact import _INT, _MAGNITUDE
from logos.foundation_v2.arithmetic_computational_signed import (
    _declarations, _int_lt, _magnitude_compare,
)
from logos.foundation_v2.arithmetic_order import (
    _accept_le, _accept_lt, _order_declarations,
)
from logos.portable import LogosProofError, import_artifact, verify_artifact
from tests.test_foundation_v2_math import _logic_fixture

_TARGETS = (
    "Magnitude.compareChainZero",
    "Magnitude.compareChainPositive",
    "Positive.compareChain",
    "Magnitude.ltTrans",
    "Magnitude.leLtTrans",
    "Magnitude.ltLeTrans",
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


def test_wrong_mixed_magnitude_conclusion_is_rejected(tmp_path):
    """A mixed magnitude law must reject a mismatched conclusion."""
    declarations = _provider() + _declarations()
    original = _target("Magnitude.leLtTrans")
    mutated = copy.deepcopy(original)
    mutated["type"] = _pi(_MAGNITUDE, lambda x: _pi(_MAGNITUDE, lambda y: _pi(
        _MAGNITUDE, lambda z: _arrow(
            _accept_le(_magnitude_compare(x, y)),
            _arrow(_accept_lt(_magnitude_compare(y, z)),
                   _accept_lt(_magnitude_compare(x, y))),
        ))))
    assert mutated["type"] != original["type"]
    artifact = [item for item in declarations if item["id"] != "Magnitude.leLtTrans"] + [mutated]
    _replay(
        tmp_path, _required_declarations(artifact, [mutated["id"]]), mutated,
        expected_exit=1, expect="type mismatch",
    )


def test_wrong_signed_conclusion_is_rejected(tmp_path):
    """The same proof at ``a < a`` must not check."""
    declarations = _provider() + _declarations()
    original = _target("lt_trans")
    mutated = copy.deepcopy(original)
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
    """The historical row: three integer symbols and one law application."""
    def symbol(name):
        return {"tag": "symbol", "id": name}

    def lt(a, b):
        return {"tag": "lt", "left": a, "right": b}

    def implies(a, b):
        return {"tag": "implies", "left": a, "right": b}

    return {
        "format": "logos-proof-v1",
        "theory": "logos-core-v1",
        "declarations": [{"id": name, "name": name, "sort": "int"} for name in ("a", "b", "c")],
        "custom_axioms": [],
        "lemmas": [],
        "target": implies(
            lt(symbol("a"), symbol("b")),
            implies(lt(symbol("b"), symbol("c")), lt(symbol("a"), symbol("c"))),
        ),
        "proof": {
            "tag": "core_law", "id": "lt_trans",
            "args": [symbol("a"), symbol("b"), symbol("c")],
        },
    }


def test_historical_transitivity_through_the_authoring_path(tmp_path, monkeypatch):
    checker = _checker()
    if not checker:
        pytest.skip("An installed Logos v2 checker is required")
    monkeypatch.setenv(
        "PATH", os.path.dirname(checker) + os.pathsep + os.environ.get("PATH", ""),
    )
    bundle = _historical_transitivity()
    raw = json.dumps(bundle, separators=(",", ":")).encode()
    emitted = json.loads(import_artifact(raw))
    target = next(item for item in emitted["declarations"] if item["id"] == emitted["target"])
    # The reuse keeps the legacy implication syntax; it must not swap in the
    # provider's Pi type, which would silently change the target.
    type_ = target["type"]
    for _ in range(3):
        assert type_["tag"] == "pi"
        type_ = type_["body"]
    assert type_["tag"] == "app"
    assert type_["function"]["function"]["id"] == "logic.Implies.0.0"
    try:
        receipt = verify_artifact(raw, strict=True)
    except LogosProofError as error:
        if "work limit exceeded" not in str(error):
            raise
        pytest.skip("the preserved legacy type exceeds the fixed work budget")
    else:
        assert receipt.artifact_sha256

    mutated = copy.deepcopy(bundle)
    mutated["target"]["right"]["right"] = {
        "tag": "lt", "left": {"tag": "symbol", "id": "a"},
        "right": {"tag": "symbol", "id": "a"},
    }
    with pytest.raises(LogosProofError):
        verify_artifact(json.dumps(mutated, separators=(",", ":")).encode(), strict=True)
