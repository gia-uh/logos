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
    source_ref: str,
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
