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
