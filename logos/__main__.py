"""`python -m logos book`: read the installed book without importing the library."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys

from logos.book import main as book_main

USAGE = """usage: python -m logos book [--json|--path|--pdf|--open|--serve]
       python -m logos check [--format v2] [--strict] FILE
       python -m logos author [--strict] FILE OUTPUT
       python -m logos inspect FILE
"""


def _proof_command(command, argv):
    from logos.portable import (
        LogosProofError, _PROGRAM_RECEIPT_FORMAT, _decode_artifact,
        inspect_artifact, verify_artifact,
    )

    parser = argparse.ArgumentParser(prog=f"python -m logos {command}")
    if command != "inspect":
        parser.add_argument("--strict", action="store_true")
    parser.add_argument("file", help="proof artifact, or - for stdin")
    if command == "author":
        parser.add_argument("output", type=Path, help="destination for checked v2 bytes")
    elif command == "check":
        parser.add_argument("--format", choices=("v2",))
    args = parser.parse_args(argv)
    try:
        artifact = sys.stdin.buffer.read() if args.file == "-" else Path(args.file).read_bytes()
        if command == "inspect":
            print(inspect_artifact(artifact), end="")
            return 0
        receipt = verify_artifact(artifact, strict=args.strict)
        if command == "author":
            args.output.write_bytes(receipt.artifact)
    except (LogosProofError, OSError) as error:
        print(error, file=sys.stderr)
        details = error.details if isinstance(error, LogosProofError) else None
        return 3 if details and details.get("exit_code") == 3 else 1
    if _decode_artifact(receipt.artifact).get("format") == _PROGRAM_RECEIPT_FORMAT:
        print(f"verified archived obligations {receipt.artifact_sha256}; live source was not revalidated")
    else:
        print(f"verified {receipt.artifact_sha256}")
    return 0


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in ("-h", "--help"):
        print(USAGE)
        return 0
    if args[0] in ("author", "check", "inspect"):
        return _proof_command(args[0], args[1:])
    if args[0] != "book":
        print(USAGE, file=sys.stderr)
        return 2
    return book_main(args[1:])


if __name__ == "__main__":
    raise SystemExit(main())
