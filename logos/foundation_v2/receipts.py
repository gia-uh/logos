"""Replay source-associated evidence against an expected foundation judgment.

Source translation, obligation generation and binding are frontend operations.
The checker independently establishes the exact type of each supplied theorem.
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from typing import Any


@dataclass(frozen=True)
class ObligationEvidence:
    """Certificate bytes and the target/type computed by the frontend."""

    artifact: bytes
    target: str
    expected_type: dict[str, Any]


@dataclass(frozen=True)
class CheckedObligation:
    name: str
    artifact_sha256: str
    judgment_json: bytes


class ObligationReplayError(ValueError):
    pass


def check_obligation(
    name: str,
    evidence: ObligationEvidence,
    *,
    checker: Path,
    cwd: Path,
    source_ref: str | None,
) -> CheckedObligation:
    """Require the same exact, postulate-free theorem in both checker modes."""
    expected = {
        "protocol_version": 2,
        "format": "logos-proof-v2",
        "foundation": "logos-foundation-v1",
        "status": "verified",
        "target": evidence.target,
        "type": evidence.expected_type,
        "assumptions": [],
        "unverified_program_ref": source_ref,
    }
    # JSON equality also distinguishes booleans from the integers 0 and 1.
    expected_json = json.dumps(expected, sort_keys=True).encode()
    command = [str(checker.resolve(strict=True)), "check", "--json"]
    for mode in ([], ["--strict"]):
        result = subprocess.run(
            [*command, *mode, "-"], input=evidence.artifact, cwd=cwd,
            capture_output=True, check=False,
        )
        if result.returncode != 0:
            diagnostic = (result.stderr or result.stdout).decode(errors="replace").strip()
            raise ObligationReplayError(
                f"{name} ({'strict' if mode else 'normal'}): "
                f"checker exited {result.returncode}: {diagnostic}"
            )
        try:
            actual_json = json.dumps(json.loads(result.stdout), sort_keys=True).encode()
        except (ValueError, UnicodeError) as error:
            raise ObligationReplayError(f"{name}: malformed checker judgment") from error
        if actual_json != expected_json:
            raise ObligationReplayError(f"{name}: checker judgment differs from expected")
    return CheckedObligation(name, sha256(evidence.artifact).hexdigest(), expected_json)


def check_regenerated_claim(
    expected_artifact: bytes,
    candidate_artifact: bytes,
    *,
    checker: Path,
    cwd: Path,
) -> CheckedObligation:
    """Replay a proof against an independently regenerated target and environment."""

    def scope(raw: bytes):
        def unique_object(pairs):
            obj = dict(pairs)
            if len(obj) != len(pairs):
                raise ValueError("duplicate JSON member")
            return obj

        try:
            bundle = json.loads(raw, object_pairs_hook=unique_object)
            target = bundle["target"]
            declarations = bundle["declarations"]
            matches = [entry for entry in declarations if entry["id"] == target]
            if len(matches) != 1 or matches[0]["kind"] != "theorem":
                raise ValueError("expected one theorem target")
            selected = matches[0]
            selected.pop("body")
            canonical_scope = json.dumps(bundle, sort_keys=True)
            return target, selected["type"], bundle.get("program_ref"), canonical_scope
        except (ValueError, TypeError, KeyError) as error:
            raise ObligationReplayError("invalid foundation claim or environment") from error

    target, type_, source_ref, expected_scope = scope(expected_artifact)
    _, _, _, actual_scope = scope(candidate_artifact)
    if actual_scope != expected_scope:
        raise ObligationReplayError("candidate claim or environment differs from regenerated source")
    return check_obligation(
        target, ObligationEvidence(candidate_artifact, target, type_),
        checker=checker, cwd=cwd, source_ref=source_ref,
    )
