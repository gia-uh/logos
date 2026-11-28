"""`python -m logos book`: read the installed book without importing the library."""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import importlib.util
from pathlib import Path
import sys

from logos.book import main as book_main

USAGE = """usage: python -m logos book [--json|--path|--pdf|--open|--serve]
       python -m logos check [--format v2] [--strict] [--source PATH:FUNCTION] FILE
       python -m logos author [--strict] [--source PATH:FUNCTION] FILE OUTPUT
       python -m logos inspect [--source PATH:FUNCTION] FILE
"""


@contextmanager
def _explicit_source(selection):
    from logos.portable import LogosProofError

    if selection is None:
        yield None
        return
    path, separator, function_name = selection.rpartition(":")
    if not separator or not path or not function_name.isidentifier():
        raise LogosProofError("expected --source PATH:FUNCTION")
    module_name = "_logos_explicit_source"
    spec = importlib.util.spec_from_file_location(module_name, Path(path).resolve())
    if spec is None or spec.loader is None:
        raise LogosProofError("expected an importable Python source file")
    module = importlib.util.module_from_spec(spec)
    previous = sys.modules.get(module_name)
    sys.modules[module_name] = module
    try:
        try:
            spec.loader.exec_module(module)
            function = getattr(module, function_name)
        except Exception as error:
            raise LogosProofError(f"could not load explicit Python source: {error}") from error
        yield function
    finally:
        if previous is None:
            del sys.modules[module_name]
        else:
            sys.modules[module_name] = previous


def _proof_command(command, argv):
    from logos.portable import (
        LogosProofError, _PROGRAM_RECEIPT_FORMAT, _decode_artifact,
        inspect_artifact, verify_artifact,
    )

    parser = argparse.ArgumentParser(prog=f"python -m logos {command}")
    if command != "inspect":
        parser.add_argument("--strict", action="store_true")
    parser.add_argument("file", help="proof artifact, or - for stdin")
    parser.add_argument("--source", metavar="PATH:FUNCTION", help="load trusted Python source for legacy program replay")
    if command == "author":
        parser.add_argument("output", type=Path, help="destination for checked v2 bytes")
    elif command == "check":
        parser.add_argument("--format", choices=("v2",))
    args = parser.parse_args(argv)
    try:
        artifact = sys.stdin.buffer.read() if args.file == "-" else Path(args.file).read_bytes()
        with _explicit_source(args.source) as source:
            if command == "inspect":
                print(inspect_artifact(artifact, source=source), end="")
                return 0
            receipt = verify_artifact(artifact, strict=args.strict, source=source)
            if command == "author":
                args.output.write_bytes(receipt.artifact)
    except (LogosProofError, OSError) as error:
        print(error, file=sys.stderr)
        details = error.details if isinstance(error, LogosProofError) else None
        return 3 if details and details.get("exit_code") == 3 else 1
    output = _decode_artifact(receipt.artifact)
    if args.source is not None:
        print(f"verified {receipt.artifact_sha256}; live source and obligations were revalidated")
    elif output.get("format") == _PROGRAM_RECEIPT_FORMAT:
        print(f"verified archived obligations {receipt.artifact_sha256}; live source was not revalidated")
    elif output.get("program_ref") is not None:
        print(f"verified {receipt.artifact_sha256}; program reference was not revalidated")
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
