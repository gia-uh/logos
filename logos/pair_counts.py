"""Author and replay strict evidence for source-bound triangular enumeration."""
from __future__ import annotations

import argparse
import hashlib
import importlib.metadata
import json
import shutil
import subprocess
import sys
from pathlib import Path

from logos._pair_contract import _pair_program
from logos._pair_proof import _prove_pair_program
from logos.contracts import LogosContractError
from logos.declarative import program_statement
from logos.kernel import ProgramRef
from logos.portable import LogosProofError, artifact_bytes
from logos.proofs import ProofSearchError


_FORMAT = "logos-source-pairs-v1"


def _encode(record):
    return json.dumps(record, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def _digest(content):
    return hashlib.sha256(content).hexdigest()


def _toolchain(checker):
    files = ("_source_binding.py", "_integer_source.py", "_pair_contract.py", "programs.py", "portable.py")
    root = Path(__file__).parent
    compiled = {filename: _digest((root / filename).read_bytes()) for filename in files}
    return {
        "frontend": importlib.metadata.version("logos-ai"),
        "translator": _digest(_encode(compiled)),
        "checker": _digest(Path(checker).read_bytes()),
        "checker_version": subprocess.run([checker, "--version"], check=True, capture_output=True, text=True).stdout.strip(),
    }


def _evidence(program):
    statement = program_statement(program)
    return json.loads(artifact_bytes(program.name, statement, (), ProgramRef(program, statement)))


def _semantic_payload(artifact):
    programs = [{name: value for name, value in program.items() if name != "obligations"}
                for program in artifact["programs"]]
    return {**{key: artifact[key] for key in ("format", "theory", "declarations", "functions", "target", "proof")},
            "programs": programs}


def _replay_strict(checker, artifact):
    checked = subprocess.run([checker, "check", "--strict", "-"], input=_encode(artifact), capture_output=True)
    if checked.returncode != 0:
        raise LogosProofError(checked.stderr.decode(errors="replace").strip())
    return checked.stdout.decode(errors="replace")


def _main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("certify", "replay"))
    parser.add_argument("source", type=Path)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("--entry", required=True, help="top-level entry point")
    parser.add_argument("--variant", choices=("savings", "panel"), required=True)
    parser.add_argument("--outer", choices=("left", "right"), required=True, help="outer endpoint of the pair")
    parser.add_argument("--accumulator", required=True, help="name of the integer count local")
    parser.add_argument("--checker", default="logos", help="standalone Rust checker path")
    args = parser.parse_args(argv)
    try:
        checker = shutil.which(args.checker)
        if checker is None:
            raise LogosProofError(f"cannot find Rust checker {args.checker!r}")
        if args.evidence.resolve() == args.source.resolve():
            raise LogosProofError("evidence and source must use different paths")
        binding, program = _pair_program(args.source, args.entry, variant=args.variant,
                                         orientation=args.outer, accumulator=args.accumulator)
        settings = {"entry": args.entry, "variant": args.variant, "outer": args.outer, "accumulator": args.accumulator}
        if args.action == "certify":
            artifact = _evidence(_prove_pair_program(program))
            summary = _replay_strict(checker, artifact)
            if _digest(args.source.read_bytes()) != binding.digest:
                raise LogosProofError("source changed during certification")
            receipt = {"format": _FORMAT, "settings": settings, "source_sha256": binding.digest,
                       "toolchain": _toolchain(checker), "proof_sha256": _digest(_encode(artifact)),
                       "artifact": artifact}
            args.evidence.write_bytes(_encode(receipt) + b"\n")
        else:
            receipt = json.loads(args.evidence.read_bytes())
            if receipt["format"] != _FORMAT or receipt["settings"] != settings:
                raise LogosProofError("source evidence refers to a different entry point or contract")
            if receipt["source_sha256"] != binding.digest:
                raise LogosProofError("source changed since certification")
            if receipt["toolchain"] != _toolchain(checker):
                raise LogosProofError("source evidence requires a different frontend or checker build")
            artifact = receipt["artifact"]
            if receipt["proof_sha256"] != _digest(_encode(artifact)):
                raise LogosProofError("the portable evidence was edited")
            if _semantic_payload(artifact) != _semantic_payload(_evidence(program)):
                raise LogosProofError("portable program and contract differ from the current source translation")
            summary = _replay_strict(checker, artifact)
            if _digest(args.source.read_bytes()) != binding.digest:
                raise LogosProofError("source changed during replay")
    except (LogosContractError, LogosProofError, ProofSearchError, OSError, KeyError,
            ValueError, TypeError, subprocess.CalledProcessError) as error:
        print(f"Inconclusive: {error}", file=sys.stderr)
        return 1
    print(f"Certified {args.entry} for {args.variant} by pair enumeration")
    print(summary, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
