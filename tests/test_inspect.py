"""Checked readings from the Python API, including authored commentary."""
from __future__ import annotations

import json
import shutil
import subprocess
import sys

import pytest

import logos
from logos import Prop

pytestmark = pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust logos CLI")

CLAIM = "Two implications compose: if P implies Q and Q implies R, then P implies R."
STRATEGY = "Reach R through Q, the proposition both implications mention."
FIRST_NOTE = "We now have Q, the premise the second implication needs."
SECOND_NOTE = "The next application reaches R."


def composed(docs: bool = True):
    if docs:
        @logos.theorem
        def compose(P: Prop, Q: Prop, R: Prop):
            """Two implications compose: if P implies Q and Q implies R, then P implies R."""
            return (P >> Q) >> ((Q >> R) >> (P >> R))

        @compose.proof
        def prove_compose(p, P, Q, R):
            """Reach R through Q, the proposition both implications mention."""
            p_to_q = p.assume(P >> Q)
            q_to_r = p.assume(Q >> R)
            given_p = p.assume(P)
            have_q = p.apply(p_to_q, given_p)
            p.note(FIRST_NOTE)
            p.note(SECOND_NOTE)
            return p.apply(q_to_r, have_q)
    else:
        @logos.theorem
        def compose(P: Prop, Q: Prop, R: Prop):
            return (P >> Q) >> ((Q >> R) >> (P >> R))

        @compose.proof
        def prove_compose(p, P, Q, R):
            p_to_q = p.assume(P >> Q)
            q_to_r = p.assume(Q >> R)
            given_p = p.assume(P)
            have_q = p.apply(p_to_q, given_p)
            return p.apply(q_to_r, have_q)

    return compose


def test_inspect_reads_the_current_receipt_and_reports_the_native_judgment(tmp_path, monkeypatch):
    theorem = composed()
    logos.check(theorem)
    receipt = theorem.receipt
    assert receipt is not None

    inspected = []
    run = subprocess.run

    def record(argv, **kwargs):
        result = run(argv, **kwargs)
        if len(argv) > 1 and argv[1] == "inspect" and kwargs.get("input") is not None:
            inspected.append((argv, kwargs["input"], result))
        return result

    monkeypatch.setattr(logos.portable.subprocess, "run", record)
    markdown = theorem.inspect()
    assert inspected and inspected[0][1] == receipt.artifact
    assert inspected[0][2].returncode == 0
    assert markdown.startswith("# Checked foundation proof\n")
    assert '`"compose"`' in markdown
    assert "## Reachable postulates\n\nNone." in markdown

    # The native reading is the checked judgment. Authored prose stays in the
    # Python authoring layer and is not part of the v2 certificate, so the
    # reading must not claim to carry it.
    assert "Author's commentary" not in markdown
    assert theorem._annotations() == {"claim": CLAIM, "strategy": STRATEGY}

    # Repeated reads describe the same receipt.
    assert theorem.inspect() == markdown
    logos.check(theorem)
    assert theorem.inspect() == markdown

    # Export writes the checked v2 bytes and an independent frontend prints
    # the same reading.
    path = tmp_path / "compose.logos"
    logos.export_proof(theorem, path)
    artifact = json.loads(path.read_bytes())
    assert artifact["format"] == "logos-proof-v2"
    assert artifact["target"] == "compose"
    declaration = next(item for item in artifact["declarations"] if item["id"] == "compose")
    assert declaration["kind"] == "theorem"
    independent = subprocess.run(
        [sys.executable, "-m", "logos", "inspect", "--strict", str(path)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert independent.stdout == markdown


def test_inspect_rejects_a_missing_or_stale_receipt():
    theorem = composed()
    with pytest.raises(logos.LogosProofError, match="call logos.check first"):
        theorem.inspect()

    logos.check(theorem)
    theorem._strategy = "A different strategy than the one that was checked."
    with pytest.raises(logos.LogosProofError, match="evidence has changed"):
        theorem.inspect()


def test_no_authored_prose_keeps_the_plain_reading():
    theorem = composed(docs=False)
    logos.check(theorem)
    markdown = theorem.inspect()
    assert "Author's commentary" not in markdown
    assert "Author's note" not in markdown
    assert markdown.startswith("# Checked foundation proof\n")
    assert "## Reachable postulates\n\nNone." in markdown


def test_a_note_cannot_change_the_proof_obligation():
    @logos.theorem
    def mismatch(P: Prop, Q: Prop):
        return (P >> Q) >> (P >> Q)

    @mismatch.proof
    def prove_mismatch(p, P, Q):
        p.assume(P >> Q)
        p.note("This sentence cannot supply the missing evidence.")
        return p.assume(P)

    with pytest.raises(logos.LogosProofError, match="does not prove the current goal"):
        logos.check(mismatch)
    assert mismatch.receipt is None
    with pytest.raises(logos.LogosProofError, match="call logos.check first"):
        mismatch.inspect()


def test_a_note_needs_an_earlier_checked_step():
    @logos.theorem
    def early(P: Prop):
        return P >> P

    @early.proof
    def prove_early(p, P):
        p.note("There is nothing to attach this to yet.")
        hypothesis = p.assume(P)
        return hypothesis

    with pytest.raises(logos.LogosProofError, match="needs an earlier proof step"):
        logos.check(early)
