"""Replay the signed chain and the mixed transitivity providers.

``Int.compareChain`` is the one signed chain theorem.  ``le_lt_trans`` and
``lt_le_trans`` project it; ``le_trans`` uses the eight ``Int`` sign shapes.
Every target must verify under normal and strict mode with no assumptions, and
a changed conclusion or a swapped premise must be rejected.
"""

import copy
import json
import os
import shutil
import subprocess

import pytest

from logos.foundation_v2.arithmetic import (
    _app, _arithmetic_declarations, _arrow, _pi, _required_declarations,
)
from logos.foundation_v2.arithmetic_compact import _INT
from logos.foundation_v2.arithmetic_computational_lex import _chain
from logos.foundation_v2.arithmetic_computational_signed import (
    _declarations, _int_lt,
)
from logos.foundation_v2.arithmetic_order import _order_declarations
from logos.portable import LogosProofError, verify_artifact
from tests.test_foundation_v2_math import _logic_fixture

def _int_le(a, b):
    return _app("Int.le", a, b)


_TARGETS = (
    "Order.chainSwap",
    "Magnitude.compareChain",
    "Magnitude.leLtTrans",
    "Magnitude.ltLeTrans",
    "Int.compareChain",
    "le_lt_trans",
    "lt_le_trans",
    "le_trans",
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
        cwd=tmp_path, text=True, capture_output=True, timeout=120,
    )
    assert result.returncode == expected_exit, result.stderr or result.stdout
    if expected_exit:
        error = json.loads(result.stderr)
        assert error["status"] == "error"
        if expect is not None:
            assert expect in error["error"], error["error"]
        return None
    receipt = json.loads(result.stdout)
    assert receipt["status"] == "verified"
    assert receipt["target"] == target["id"]
    assert receipt["assumptions"] == []
    return receipt


def _target(name, declarations=None):
    pool = declarations if declarations is not None else _provider() + _declarations()
    return {declaration["id"]: declaration for declaration in pool}[name]


@pytest.mark.parametrize("name", _TARGETS)
@pytest.mark.parametrize("strict", [True, False])
def test_mixed_target_has_no_assumptions(tmp_path, name, strict):
    declarations = _provider() + _declarations()
    target = _target(name, declarations)
    _replay(
        tmp_path, _required_declarations(declarations, [name]), target,
        strict=strict,
    )


def test_equal_conclusion_is_rejected(tmp_path):
    """``le_lt_trans`` proving ``a < a`` must not check."""
    declarations = _provider() + _declarations()
    original = _target("le_lt_trans", declarations)
    mutated = copy.deepcopy(original)
    mutated["type"] = _pi(_INT, lambda a: _pi(_INT, lambda b: _pi(
        _INT, lambda c: _arrow(
            _int_le(a, b), _arrow(_int_lt(b, c), _int_lt(a, a)),
        ))))
    assert mutated["type"] != original["type"]
    pool = [item for item in declarations if item["id"] != "le_lt_trans"] + [mutated]
    _replay(
        tmp_path, _required_declarations(pool, ["le_lt_trans"]), mutated,
        expected_exit=1,
    )


def test_swapped_premises_are_rejected(tmp_path):
    """A ``le b a`` first premise cannot use the ``a <= b`` proof."""
    declarations = _provider() + _declarations()
    original = _target("le_lt_trans", declarations)
    mutated = copy.deepcopy(original)
    mutated["type"] = _pi(_INT, lambda a: _pi(_INT, lambda b: _pi(
        _INT, lambda c: _arrow(
            _int_le(b, a), _arrow(_int_lt(b, c), _int_lt(a, c)),
        ))))
    pool = [item for item in declarations if item["id"] != "le_lt_trans"] + [mutated]
    _replay(
        tmp_path, _required_declarations(pool, ["le_lt_trans"]), mutated,
        expected_exit=1,
    )


def test_inapplicable_strict_premise_is_rejected(tmp_path):
    """A ``b < a`` second premise is not the archived ``b < c``."""
    declarations = _provider() + _declarations()
    original = _target("le_lt_trans", declarations)
    mutated = copy.deepcopy(original)
    mutated["type"] = _pi(_INT, lambda a: _pi(_INT, lambda b: _pi(
        _INT, lambda c: _arrow(
            _int_le(a, b), _arrow(_int_lt(b, a), _int_lt(a, c)),
        ))))
    pool = [item for item in declarations if item["id"] != "le_lt_trans"] + [mutated]
    _replay(
        tmp_path, _required_declarations(pool, ["le_lt_trans"]), mutated,
        expected_exit=1,
    )


def test_swapped_chain_indices_are_rejected(tmp_path):
    """``Int.compareChain`` at ``chain a b b`` must not check."""
    declarations = _provider() + _declarations()
    original = _target("Int.compareChain", declarations)
    mutated = copy.deepcopy(original)
    mutated["type"] = _pi(_INT, lambda a: _pi(_INT, lambda b: _pi(
        _INT, lambda c: _chain(
            _app("Int.compare", a, b), _app("Int.compare", b, c),
            _app("Int.compare", b, a),
        ))))
    pool = [item for item in declarations if item["id"] != "Int.compareChain"] + [mutated]
    _replay(
        tmp_path, _required_declarations(pool, ["Int.compareChain"]), mutated,
        expected_exit=1, expect="type mismatch",
    )


def test_archived_row39_reaches_the_providers(tmp_path):
    """Row 39 verifies through the installed providers with its exact target."""
    path = ("/home/apiad/Workspace/.playground/logos-core-audit-f637/"
            "lt_trans.logos")
    if not os.path.exists(path):
        pytest.skip("archived row 39 is not present")
    data = open(path, "rb").read()
    receipt = verify_artifact(data, strict=True)
    artifact = json.loads(receipt.artifact)
    target = artifact["declarations"][-1]
    assert target["id"] == artifact["target"] == "legacy.target"
    # The direct proof keeps the exact statement and needs no neutral helper.
    assert not any(item["id"].startswith("logic.checked")
                   for item in artifact["declarations"])
    # The archived target closes over the bundle's unused Seq binder too.
    domains = []
    node = target["type"]
    while node["tag"] == "pi":
        domains.append(node["domain"])
        node = node["body"]
    assert [entry.get("id") for entry in domains[:4]] == ["Int", "Int", "Int", "Seq"]


def test_archived_row54_inlines_its_single_use_lemma(tmp_path):
    """The composed row proves the open target without a second closed copy."""
    path = ("/home/apiad/Workspace/.playground/logos-core-audit-f637/"
            "closed-lt_trans.json")
    if not os.path.exists(path):
        pytest.skip("archived row 54 is not present")
    receipt = verify_artifact(open(path, "rb").read(), strict=True)
    artifact = json.loads(receipt.artifact)
    names = [item["id"] for item in artifact["declarations"]]
    assert "derived_lt_trans" not in names
    target = artifact["declarations"][-1]
    assert target["id"] == artifact["target"] == "legacy.target"
    domains = []
    node = target["type"]
    while node["tag"] == "pi":
        domains.append(node["domain"])
        node = node["body"]
    assert [entry.get("id") for entry in domains[:4]] == ["Int", "Int", "Int", "Seq"]


def test_malformed_archived_row39_is_rejected(tmp_path):
    """A row-39 proof that applies ``le_lt_trans`` to the wrong witness fails."""
    path = ("/home/apiad/Workspace/.playground/logos-core-audit-f637/"
            "lt_trans.logos")
    if not os.path.exists(path):
        pytest.skip("archived row 39 is not present")
    data = json.loads(open(path, "rb").read())
    # The innermost premise of the archived proof must be the ``b < c``
    # hypothesis; ``a < b`` has the wrong type.
    data["proof"]["body"]["body"]["premise"] = {"tag": "hyp_ref", "binder": "ab"}
    with pytest.raises(LogosProofError):
        verify_artifact(json.dumps(data).encode("utf-8"), strict=True)
