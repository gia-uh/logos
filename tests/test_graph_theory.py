"""Strict replay of the general graph derivations."""

import json
import shutil

import pytest

from logos import LogosProofError, check, export_proof
from logos.domains.graph_theory import path_membership_transport
from logos.portable import verify_artifact

pytestmark = pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust logos checker")


def _nodes(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from _nodes(child)
    elif isinstance(value, list):
        for child in value:
            yield from _nodes(child)


def test_path_transport_quantifies_graph_data_and_replays(tmp_path):
    check(path_membership_transport)
    receipt = export_proof(path_membership_transport, tmp_path / "path.logos")
    verify_artifact(receipt.artifact, strict=True)
    proof = json.loads(receipt.artifact)

    target = proof["target"]
    binders = []
    while target["tag"] == "forall":
        binders.append((target["name"], target["sort"]))
        target = target["body"]
    assert binders == [
        ("order", "int"), ("adjacency", "seq"), ("subset", "seq"),
        ("path", "seq"), ("end", "int"),
    ]
    inductions = [node for node in _nodes(proof["proof"]) if node.get("tag") == "induction"]
    assert len(inductions) == 1
    induction = inductions[0]
    induction["step"] = induction["base"]
    with pytest.raises(LogosProofError, match="Rust logos check failed"):
        verify_artifact(json.dumps(proof).encode(), strict=True)
