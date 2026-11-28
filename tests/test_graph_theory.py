"""Strict replay of the general graph derivations."""

import json
import shutil
from pathlib import Path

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


def test_actual_graph_and_tree_instances(monkeypatch, tmp_path):
    monkeypatch.syspath_prepend(str(Path(__file__).resolve().parents[1] / "book" / "examples"))
    from general_graph_proofs import main

    main(tmp_path)
    for filename, dependency in [
        ("path-fixture.logos", "path_membership_transport"),
        ("path-singleton.logos", "path_membership_transport"),
        ("tree-fixture.logos", "color_parent_tree_prefix"),
    ]:
        artifact = (tmp_path / filename).read_bytes()
        verify_artifact(artifact, strict=True)
        proof = json.loads(artifact)
        assert any(node.get("tag") == "theorem_ref" and node["id"] == dependency
                   for node in _nodes(proof["proof"]))

        if filename == "path-fixture.logos":
            adjacency_application = next(
                node for node in _nodes(proof["proof"])
                if node.get("tag") == "forall_elim"
                and node["proof"].get("tag") == "forall_elim"
                and node["proof"]["proof"].get("id") == dependency
            )
            adjacency_application["term"] = {"tag": "empty"}
            with pytest.raises(LogosProofError, match="Rust logos check failed"):
                verify_artifact(json.dumps(proof).encode(), strict=True)


def test_tree_induction_rejects_a_corrupted_witness(tmp_path):
    from logos.domains.graph_theory import color_parent_tree_prefix

    check(color_parent_tree_prefix)
    receipt = export_proof(color_parent_tree_prefix, tmp_path / "tree.logos")
    verify_artifact(receipt.artifact, strict=True)
    proof = json.loads(receipt.artifact)
    introduced = next(node for node in _nodes(proof["lemmas"])
                      if node.get("tag") == "exists_intro" and node["goal"]["sort"] == "seq")
    introduced["witness"] = {"tag": "empty"}
    with pytest.raises(LogosProofError, match="Rust logos check failed"):
        verify_artifact(json.dumps(proof).encode(), strict=True)


def test_numbering_pullback_constructs_original_graph_coloring(tmp_path):
    from logos.domains.graph_theory import color_graph_with_parent_numbering

    check(color_graph_with_parent_numbering)
    receipt = export_proof(color_graph_with_parent_numbering, tmp_path / "numbering.logos")
    verify_artifact(receipt.artifact, strict=True)
    bundle = json.loads(receipt.artifact)
    assert any(node.get("tag") == "theorem_ref" and
               node.get("id") == "coloring_respects_numbered_graph"
               for node in _nodes(bundle["lemmas"]))
