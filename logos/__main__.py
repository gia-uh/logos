"""`python -m logos book`: read the installed book without importing the library."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys

from logos.book import main as book_main

USAGE = """usage: python -m logos book [--json|--path|--pdf|--open|--serve]
       python -m logos check [--format v1|v2] [--strict] FILE
       python -m logos author [--strict] FILE OUTPUT
"""


def _proof_command(command, argv):
    from logos.portable import LogosProofError, _decode_artifact, import_artifact, verify_artifact
    from logos.foundation_v2.wire import FORMAT

    parser = argparse.ArgumentParser(prog=f"python -m logos {command}")
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("file", help="proof artifact, or - for stdin")
    if command == "author":
        parser.add_argument("output", type=Path, help="destination for checked v2 bytes")
    else:
        parser.add_argument("--format", choices=("v1", "v2"))
    args = parser.parse_args(argv)
    try:
        artifact = sys.stdin.buffer.read() if args.file == "-" else Path(args.file).read_bytes()
        format_ = _decode_artifact(artifact).get("format")
        if command == "author" or (args.format == "v2" and format_ != FORMAT):
            artifact = import_artifact(artifact)
        elif args.format == "v1" and format_ != "logos-proof-v1":
            raise LogosProofError("expected a v1 proof artifact")
        receipt = verify_artifact(artifact, strict=args.strict)
        if command == "author":
            args.output.write_bytes(receipt.artifact)
    except (LogosProofError, OSError) as error:
        print(error, file=sys.stderr)
        details = error.details if isinstance(error, LogosProofError) else None
        return 3 if details and details.get("exit_code") == 3 else 1
    print(f"verified {receipt.artifact_sha256}")
    return 0


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in ("-h", "--help"):
        print(USAGE)
        return 0
    if args[0] in ("author", "check"):
        return _proof_command(args[0], args[1:])
    if args[0] != "book":
        print(USAGE, file=sys.stderr)
        return 2
    return book_main(args[1:])


if __name__ == "__main__":
    raise SystemExit(main())
