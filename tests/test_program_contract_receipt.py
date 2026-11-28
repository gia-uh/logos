"""Loop contracts export a v2 program receipt, not a v1 program proof."""
import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

import logos
from logos.contracts import LogosContractError
from logos.expr import Lit
from logos.portable import LogosProofError, verify_artifact

CHECKER = shutil.which("logos")
requires_checker = pytest.mark.skipif(CHECKER is None, reason="install the Rust logos CLI")


def guarded(n: int) -> int:
    while 0 < n:
        n = n - 1
    return n


@logos.theorem(about=guarded)
def guarded_zero(n, *, result):
    return logos.program_contract(
        requires=(n == 0),
        ensures=(result == 0),
        invariant=(n == 0),
        variant=Lit(0),
    )


@requires_checker
def test_loop_contract_exports_a_replayable_program_receipt(tmp_path):
    guarded_zero.check()
    assert guarded_zero.certified
    assert list(guarded_zero.program.obligations) == [
        "loop0.preserve",
        "loop0.exit",
        "loop0.variant_nonnegative",
        "loop0.variant_decreases",
        "main",
    ]

    certificate = tmp_path / "guarded.logos"
    receipt = logos.export_proof(guarded_zero, certificate)
    data = json.loads(receipt.artifact)
    assert data["format"] == "logos-program-receipt-v2"
    assert data["root"] == data["programs"][-1]["source_ref"]
    assert [entry["name"] for entry in data["programs"][-1]["obligations"]] == [
        "loop0.preserve",
        "loop0.exit",
        "loop0.variant_nonnegative",
        "loop0.variant_decreases",
        "main",
    ]
    assert guarded_zero.verify(certificate) == receipt
    assert verify_artifact(receipt.artifact, strict=True) == receipt
    assert "source and its callees were revalidated" in guarded_zero.inspect()

    result = subprocess.run(
        [sys.executable, "-m", "logos", "check", "--strict", str(certificate)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    assert "verified archived obligations" in result.stdout
    assert "live source was not revalidated" in result.stdout


@requires_checker
def test_program_receipt_refuses_forged_missing_and_stale_evidence(tmp_path):
    guarded_zero.check()
    certificate = tmp_path / "guarded.logos"
    receipt = logos.export_proof(guarded_zero, certificate)

    forged = json.loads(receipt.artifact)
    forged["programs"][0]["obligations"][0]["judgment"]["target"] = "forged"
    path = tmp_path / "forged.logos"
    path.write_text(json.dumps(forged), encoding="utf-8")
    with pytest.raises(LogosProofError, match="differs|target"):
        verify_artifact(path.read_bytes(), strict=True)

    missing = json.loads(receipt.artifact)
    missing["programs"][0]["obligations"].pop(0)
    path = tmp_path / "missing.logos"
    path.write_text(json.dumps(missing), encoding="utf-8")
    with pytest.raises(LogosContractError, match="does not cover exactly"):
        guarded_zero.verify(path)

    assert guarded_zero.receipt == receipt
    original = guarded.__code__
    try:
        guarded.__code__ = (lambda n: n).__code__
        assert guarded_zero.receipt is None
        with pytest.raises(LogosContractError, match="does not match the imported code object"):
            guarded_zero.check()
    finally:
        guarded.__code__ = original
    assert guarded_zero.check().certified
