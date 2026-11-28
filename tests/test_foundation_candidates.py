import json
import os
from pathlib import Path

import pytest

from logos.foundation_v2.graphs_candidates import GRAPH_CANDIDATES
from logos.foundation_v2.receipts_candidates import PANEL_THRESHOLD_LEMMAS, _savings_input


def test_frozen_graph_evidence_ids_are_distinct():
    assert len(GRAPH_CANDIDATES) == 9
    assert len({candidate.source_revision for candidate in GRAPH_CANDIDATES}) == 2
    assert len({candidate.target_sha256 for candidate in GRAPH_CANDIDATES}) == 9
    assert len({candidate.artifact_sha256 for candidate in GRAPH_CANDIDATES}) == 9
    assert len(set(PANEL_THRESHOLD_LEMMAS)) == 7


def test_graph_candidate_inputs_match_frozen_bytes(tmp_path):
    evidence = os.environ.get("LOGOS_GRAPH_CANDIDATE_EVIDENCE")
    if evidence is None:
        pytest.skip("set LOGOS_GRAPH_CANDIDATE_EVIDENCE to the frozen evidence root")
    for row in GRAPH_CANDIDATES:
        directory = Path(evidence) / f"ordinary-candidate-{row.source_revision[:7]}"
        bundle = json.loads(row._read_input(directory))
        assert bundle["format"] == "logos-proof-v1"
        assert bundle["custom_axioms"] == []
    row = GRAPH_CANDIDATES[-1]
    (tmp_path / row.filename).write_bytes(b"{}")
    with pytest.raises(ValueError, match="digest differs"):
        row._read_input(tmp_path)


def test_savings_receipt_detects_source_or_evidence_changes(tmp_path):
    evidence = os.environ.get("LOGOS_SAVINGS_CANDIDATE_EVIDENCE")
    if evidence is None:
        pytest.skip("set LOGOS_SAVINGS_CANDIDATE_EVIDENCE to the frozen evidence directory")
    directory = Path(evidence)
    source = directory / "counting.py"
    proof = directory / "savings-artifact.logos"
    frozen = _savings_input(source, proof)
    data = json.loads(frozen.proof)
    assert data["name"] == frozen.entry
    assert [len(program["obligations"]) for program in data["programs"]] == [13, 42, 2]
    assert data["custom_axioms"] == []
    mutant = tmp_path / "counting.py"
    mutant.write_bytes(frozen.source.replace(b"before + across + after", b"before - across + after"))
    with pytest.raises(ValueError, match="source digest differs"):
        _savings_input(mutant, proof)
    bad_proof = tmp_path / "proof.logos"
    bad_proof.write_bytes(frozen.proof + b"\n")
    with pytest.raises(ValueError, match="proof digest differs"):
        _savings_input(source, bad_proof)


def test_universal_path_target_is_exact_before_proof_elaboration():
    from logos.foundation_v2.graphs_candidates import _path_membership_target

    evidence = os.environ.get("LOGOS_GRAPH_CANDIDATE_EVIDENCE")
    if evidence is None:
        pytest.skip("set LOGOS_GRAPH_CANDIDATE_EVIDENCE to the frozen evidence root")
    row = next(candidate for candidate in GRAPH_CANDIDATES
               if candidate.filename == "path_membership_transport.logos")
    directory = Path(evidence) / f"ordinary-candidate-{row.source_revision[:7]}"
    assert _path_membership_target() == json.loads(row._read_input(directory))["target"]


def test_universal_path_type_forms_in_native_environment(tmp_path):
    checker = os.environ.get("LOGOS_FOUNDATION_CHECKER")
    if checker is None:
        pytest.skip("set LOGOS_FOUNDATION_CHECKER to the installed foundation checker")
    wire = pytest.importorskip("logos.foundation_v2.wire")
    pytest.importorskip("logos.foundation_v2.arithmetic_order")

    from logos.foundation_v2.graphs_path import _elaborate_path_target
    from logos.foundation_v2.receipts import _check_regenerated_claim

    formula, declarations = _elaborate_path_target()
    claim = wire.definition("graph.path_claim", wire.universe(0), formula)
    # The kernel checks every declaration, even when the selected theorem
    # doesn't use it. The selected identity asserts no graph theorem.
    identity = wire.theorem(
        "identity",
        wire.pi(wire.universe(0), wire.pi(wire.var(0), wire.var(1))),
        wire.lam(wire.universe(0), wire.lam(wire.var(0), wire.var(0))),
    )
    artifact = wire.encode([*declarations, claim, identity], identity["id"])
    _check_regenerated_claim(artifact, artifact, checker=Path(checker), cwd=tmp_path)


def test_savings_inventory_matches_the_ordered_original_obligations():
    import hashlib

    evidence = os.environ.get("LOGOS_SAVINGS_CANDIDATE_EVIDENCE")
    if evidence is None:
        pytest.skip("set LOGOS_SAVINGS_CANDIDATE_EVIDENCE to the frozen evidence directory")
    directory = Path(evidence)
    frozen = _savings_input(directory / "counting.py", directory / "savings-artifact.logos")
    input_ = json.loads(frozen.proof)
    inventory = json.loads((Path(__file__).parent / "fixtures/foundation_savings_vcs.json").read_bytes())
    canonical = json.dumps(input_, sort_keys=True, separators=(",", ":")).encode()
    assert hashlib.sha256(canonical).hexdigest() == inventory["canonical_artifact_json_sha256"]
    names = {function["id"]: function["name"] for function in input_["functions"]}

    pairs = [
        (names[program["function"]], item["id"],
         hashlib.sha256(json.dumps(item["proof"], sort_keys=True, separators=(",", ":")).encode()).hexdigest())
        for program in input_["programs"]
        for item in program["obligations"]
    ]
    indexed = [
        (row["program"], row["obligation"], row["frozen_proof_sha256"])
        for row in inventory["rows"]
    ]
    assert len(indexed) == 57
    assert indexed == pairs
    assert {row["proof"] for row in inventory["completed_panel_inputs"]} == set(PANEL_THRESHOLD_LEMMAS)
