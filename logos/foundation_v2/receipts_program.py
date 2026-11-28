"""Python envelopes for separately native-checked source obligations."""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path

from logos.portable import LogosProofError, ProofReceipt, _checker_executable

from .programs import _check_program
from .receipts import _ObligationEvidence, _ObligationReplayError, _check_obligation


_PROGRAM_RECEIPT_FORMAT = "logos-program-receipt-v2"


def _encode_program_receipt(programs) -> ProofReceipt:
    rows = [
        {
            "source_ref": program.source_ref,
            "obligations": [
                {
                    "name": obligation.name,
                    "artifact": obligation.artifact.decode(),
                    "artifact_sha256": obligation.artifact_sha256,
                    "judgment": json.loads(obligation.judgment_json),
                }
                for obligation in program.obligations
            ],
        }
        for program in programs
    ]
    envelope = {"format": _PROGRAM_RECEIPT_FORMAT, "root": rows[-1]["source_ref"], "programs": rows}
    artifact = (json.dumps(envelope, sort_keys=True, separators=(",", ":")) + "\n").encode()
    return ProofReceipt(artifact, sha256(artifact).hexdigest())


def _read_program_receipt(artifact: bytes):
    def unique(pairs):
        result = dict(pairs)
        if len(result) != len(pairs):
            raise ValueError("duplicate JSON member")
        return result

    try:
        envelope = json.loads(artifact, object_pairs_hook=unique)
        if set(envelope) != {"format", "root", "programs"} or envelope["format"] != _PROGRAM_RECEIPT_FORMAT:
            raise ValueError("invalid receipt format")
        programs = envelope["programs"]
        if not isinstance(programs, list) or not programs:
            raise ValueError("missing receipt programs")
        refs = set()
        for program in programs:
            if set(program) != {"source_ref", "obligations"}:
                raise ValueError("invalid receipt program")
            ref = program["source_ref"]
            if not isinstance(ref, str) or not ref or ref in refs:
                raise ValueError("duplicate or invalid source reference")
            refs.add(ref)
            obligations = program["obligations"]
            if not isinstance(obligations, list) or not obligations:
                raise ValueError("missing program obligations")
            names = set()
            for entry in obligations:
                if set(entry) != {"name", "artifact", "artifact_sha256", "judgment"}:
                    raise ValueError("invalid obligation receipt")
                name, data = entry["name"], entry["artifact"].encode()
                if not isinstance(name, str) or not name or name in names:
                    raise ValueError("duplicate or invalid obligation name")
                names.add(name)
                if sha256(data).hexdigest() != entry["artifact_sha256"]:
                    raise ValueError(f"{name}: obligation artifact digest differs")
                if not isinstance(entry["judgment"], dict):
                    raise ValueError("invalid obligation judgment")
        if envelope["root"] != programs[-1]["source_ref"]:
            raise ValueError("root is not the last program")
        return programs
    except (ValueError, TypeError, KeyError, AttributeError) as error:
        raise LogosProofError(f"invalid program receipt: {error}") from error


def _verify_program_receipt(artifact: bytes, *, checker=None) -> ProofReceipt:
    """Replay the archived obligations; live source association is external."""
    programs = _read_program_receipt(artifact)
    executable = Path(_checker_executable() if checker is None else checker)
    try:
        for program in programs:
            for entry in program["obligations"]:
                judgment = entry["judgment"]
                checked = _check_obligation(
                    entry["name"], _ObligationEvidence(
                        entry["artifact"].encode(), judgment["target"], judgment["type"],
                    ),
                    checker=executable, cwd=Path.cwd(), source_ref=program["source_ref"],
                )
                if json.loads(checked.judgment_json) != judgment:
                    raise LogosProofError(f"{entry['name']}: archived judgment differs")
    except (KeyError, TypeError, _ObligationReplayError) as error:
        raise LogosProofError(f"cannot replay program receipt: {error}") from error
    return ProofReceipt(artifact, sha256(artifact).hexdigest())


def _inspect_program_receipt(artifact: bytes, *, checker=None, source_revalidated=False) -> str:
    _verify_program_receipt(artifact, checker=checker)
    lines = [
        "# Checked program obligations", "",
        "Each theorem was checked by the native foundation checker with zero postulates.",
        "The Python frontend generates obligations and associates them with source.",
        "The bound Python source and its callees were revalidated." if source_revalidated
        else "This detached replay does not revalidate live source.", "",
    ]
    for program in _read_program_receipt(artifact):
        lines.append(f"## {program['source_ref']}")
        lines.extend(f"- {item['name']}: verified" for item in program["obligations"])
        lines.append("")
    return "\n".join(lines)


def _verify_bound_program(function, *, artifact=None):
    """Check a fresh source, or match a stored receipt against that source."""
    candidates = None
    if artifact is not None:
        candidates = {
            (program["source_ref"], entry["name"]): entry["artifact"].encode()
            for program in _read_program_receipt(artifact)
            for entry in program["obligations"]
        }
    programs = _check_program(
        function, checker=Path(_checker_executable()), cwd=Path.cwd(), candidates=candidates,
    )
    receipt = _encode_program_receipt(programs)
    if artifact is not None and receipt.artifact != artifact:
        raise LogosProofError("stored program receipt differs from regenerated judgments")
    return receipt, programs
