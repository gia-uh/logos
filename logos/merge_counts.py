"""Author and replay source-bound returned-count evidence for the merges."""
from __future__ import annotations

import argparse
import importlib.metadata
import json
import shutil
import subprocess
import sys
from pathlib import Path

from logos._count_search import count_search_class
from logos._functional_source import _FunctionTerms, _lower_functional_source
from logos._merge_contract import merge_invariant, merge_variant, ordered
from logos._panel_transport import _panel_terms
from logos._pair_contract import _values_in_domain
from logos._rectangle_transport import _rectangle_folds
from logos._sequence_proof import _prove_functional_program
from logos._triangle_split import _triangle_split
from logos.contracts import LogosContractError
from logos.declarative import program_statement
from logos.expr import ForallNode, Lit, Var
from logos.kernel import ProgramRef
from logos.pair_counts import _digest, _encode, _semantic_payload
from logos.portable import LogosProofError, artifact_bytes
from logos.proofs import ProofSearchError
from logos.sequence import _first, _second, length, nth

_FORMAT = "logos-source-merge-count-v1"
_WIDTH = 2_000_000_000
_QUERY = Var("query", int)


_TOOLCHAIN_FILES = (
    "_source_binding.py", "_integer_source.py", "_pair_contract.py",
    "_pair_proof.py", "_functional_source.py", "_sequence_proof.py",
    "_order_tactic.py", "_merge_contract.py", "_merge_lemmas.py",
    "_merge_order.py", "_merge_count.py", "_merge_total.py",
    "_rectangle_transport.py", "_triangle_split.py", "_triangle_transport.py",
    "_panel_transport.py", "_prefix_fold.py", "_slice_fold.py",
    "_element_fold.py", "_concat_fold.py", "_weighted_search.py",
    "_count_search.py", "merge_counts.py", "programs.py", "portable.py",
)


def _merge_toolchain(checker):
    root = Path(__file__).parent
    compiled = {
        filename: _digest((root / filename).read_bytes())
        for filename in _TOOLCHAIN_FILES
    }
    return {
        "frontend": importlib.metadata.version("logos-ai"),
        "translator": _digest(_encode(compiled)),
        "checker": _digest(Path(checker).read_bytes()),
        "checker_version": subprocess.run(
            [checker, "--version"], check=True, capture_output=True, text=True
        ).stdout.strip(),
    }


def _weight(value, threshold):
    return (value - threshold + _WIDTH - 1) // _WIDTH


def _savings_terms():
    row, prefix, cross, right, *_ = _triangle_split(factor=1)
    _, rank, _, _, _, rowmajor, colmajor = _rectangle_folds()
    return prefix, rank, rowmajor, colmajor


def _conserved(rank, source, output):
    bound = length(source)
    return ForallNode(
        _QUERY, rank(bound, source, _QUERY) == rank(bound, output, _QUERY)
    )


def _additive(rank, left, right, output):
    return ForallNode(
        _QUERY,
        rank(length(output), output, _QUERY)
        == rank(length(left), left, _QUERY) + rank(length(right), right, _QUERY),
    )


def _count_loop(left, right, merged, i, j, across, rank, rowmajor):
    return (
        merge_invariant(left, right, merged, i, j)
        & _values_in_domain(left) & _values_in_domain(right)
        & _values_in_domain(merged)
        & (across == rowmajor(j, left, right, length(left)))
        & _additive_loop(rank, left, right, merged, i, j)
    )


def _additive_loop(rank, left, right, merged, i, j):
    return ForallNode(
        _QUERY,
        rank(length(merged), merged, _QUERY)
        == rank(i, left, _QUERY) + rank(j, right, _QUERY),
    )


def _savings_contracts():
    prefix, rank, rowmajor, colmajor = _savings_terms()

    def loop(variables, cursor):
        return (
            _count_loop(
                variables["left"], variables["right"], variables["merged"],
                variables["i"], variables["j"], variables["across"],
                rank, rowmajor,
            ),
            merge_variant(variables["left"], variables["right"],
                          variables["i"], variables["j"]),
        )

    def sorted_ensures(xs, result):
        output = _first(result)
        return (
            (length(output) == length(xs))
            & ordered(length(output), output)
            & _values_in_domain(output)
            & _conserved(rank, xs, output)
            & (_second(result) == prefix(length(xs), xs))
        )

    def combine_requires(left, right):
        return (
            ordered(length(left), left) & ordered(length(right), right)
            & _values_in_domain(left) & _values_in_domain(right)
        )

    def combine_ensures(left, right, result):
        output = _first(result)
        return (
            (length(output) == length(left) + length(right))
            & ordered(length(output), output)
            & _values_in_domain(output)
            & _additive(rank, left, right, output)
            & (_second(result) == colmajor(length(left), left, right, length(right)))
        )

    return {
        "savings_merge": _FunctionTerms(
            _values_in_domain,
            lambda xs, result: result == prefix(length(xs), xs),
        ),
        "sorted_savings": _FunctionTerms(
            _values_in_domain, sorted_ensures, measure=length
        ),
        "combine_savings": _FunctionTerms(
            combine_requires, combine_ensures, (loop,)
        ),
    }


def _panel_terms_contract():
    row, prefix, cross, right, *_ = _triangle_split(factor=2)
    weight1, rank1, weight2, rank2, row2, rowsum2, colsum2, rowmajor2, colmajor2 = \
        _panel_terms()
    return prefix, rank1, rank2, row2, colmajor2


def _panel_weight_one(value, threshold):
    return (value - threshold + _WIDTH - 1) // _WIDTH


def _panel_weight_two(value, threshold):
    return (2 * value - threshold + _WIDTH - 1) // _WIDTH


def _panel_contracts():
    from logos._merge_count import _rectangle_folds
    from logos._panel_count import _panel_count_lemmas
    from logos._panel_transport import _panel_laws

    prefix, rank1, rank2, row2, colmajor2 = _panel_terms_contract()
    prefix_below = _panel_count_lemmas()[0]

    def count_outer(variables, cursor):
        left, right, j = variables["left"], variables["right"], variables["j"]
        count, before, after = variables["count"], variables["before"], variables["after"]
        return (
            (Lit(0) <= cursor) & (cursor <= length(left))
            & (Lit(0) <= j) & (j <= length(right))
            & ordered(length(left), left) & ordered(length(right), right)
            & _values_in_domain(left) & _values_in_domain(right)
            & (count == before + after + colmajor2(cursor, left, right, length(right)))
            & ((cursor < length(left)) >> _panel_prefix(right, nth(left, cursor), j))
        ), length(left) - cursor

    def count_inner(variables, cursor):
        left, right, j = variables["left"], variables["right"], variables["j"]
        count, before, after = variables["count"], variables["before"], variables["after"]
        outer = variables["_logos_cursor_0"]
        x = variables["x"]
        return (
            (Lit(0) <= j) & (j <= length(right))
            & (Lit(0) <= outer) & (outer < length(left)) & (outer <= length(left))
            & ordered(length(left), left) & ordered(length(right), right)
            & _values_in_domain(left) & _values_in_domain(right)
            & (count == before + after + colmajor2(outer, left, right, length(right)))
            & _panel_prefix(right, x, j)
        ), length(right) - j

    def merge_loop(variables, cursor):
        left, right, merged = variables["left"], variables["right"], variables["merged"]
        i, j = variables["i"], variables["j"]
        count, before, after = variables["count"], variables["before"], variables["after"]
        return (
            merge_invariant(left, right, merged, i, j)
            & _values_in_domain(left) & _values_in_domain(right)
            & _values_in_domain(merged)
            & (count == before + after + colmajor2(length(left), left, right, length(right)))
            & _additive_loop(rank1, left, right, merged, i, j)
            & _additive_loop(rank2, left, right, merged, i, j)
        ), merge_variant(left, right, i, j)

    def visit_ensures(part, result):
        output = _first(result)
        return (
            (length(output) == length(part))
            & ordered(length(output), output)
            & _values_in_domain(output)
            & _conserved(rank1, part, output)
            & _conserved(rank2, part, output)
            & (_second(result) == prefix(length(part), part))
        )

    return {
        "panel_merge": _FunctionTerms(
            _values_in_domain,
            lambda xs, result: result == prefix(length(xs), xs),
        ),
        "panel_merge.visit": _FunctionTerms(
            _values_in_domain, visit_ensures,
            (count_outer, count_inner, merge_loop), measure=length,
        ),
    }


def _panel_prefix(right, x, j):
    position = Var("position", int)
    return ForallNode(
        position,
        ((Lit(0) <= position) & (position < j)) >> (x > 2 * nth(right, position)),
    )


def _panel_program(source, entry, *, prove=True):
    _, program, programs = _lower_functional_source(
        source, entry, _panel_contracts()
    )
    if prove:
        prefix, rank1, rank2, row2, colmajor2 = _panel_terms_contract()
        search = count_search_class(
            2, rank1, _panel_weight_one, rank2, _panel_weight_two
        )
        for dependency in reversed(programs):
            _prove_functional_program(dependency, search=search)
    else:
        program.obligations = {}
    statement = program_statement(program)
    artifact = artifact_bytes(
        program.name, statement, (), ProgramRef(program, statement),
        refresh_lemmas=prove,
    )
    return program, artifact


def _savings_program(source, entry, *, prove=True):
    _, program, programs = _lower_functional_source(
        source, entry, _savings_contracts()
    )
    if prove:
        search = count_search_class(1, _rectangle_folds()[1], _weight)
        for dependency in reversed(programs):
            _prove_functional_program(dependency, search=search)
    else:
        program.obligations = {}
    statement = program_statement(program)
    artifact = artifact_bytes(
        program.name, statement, (), ProgramRef(program, statement),
        refresh_lemmas=prove,
    )
    return program, artifact


def _merge_payload(artifact):
    """The source-bound part; function declarations come from the cited lemmas."""
    payload = _semantic_payload(artifact)
    return {key: payload[key] for key in ("format", "theory", "declarations", "target", "proof", "programs")}


def _replay_strict(checker, artifact):
    checked = subprocess.run(
        [checker, "check", "--strict", "-"], input=artifact, capture_output=True
    )
    if checked.returncode != 0:
        raise LogosProofError(checked.stderr.decode(errors="replace").strip())
    return checked.stdout.decode(errors="replace")


def _savings_evidence(source, entry, *, prove=True):
    builder = _panel_program if entry == "panel_merge" else _savings_program
    program, artifact = builder(source, entry, prove=prove)
    return program, json.loads(artifact), artifact


def _main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("certify", "replay"))
    parser.add_argument("source", type=Path)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("--entry", choices=("savings_merge", "panel_merge"), required=True)
    parser.add_argument("--checker", default="logos", help="standalone Rust checker path")
    args = parser.parse_args(argv)
    try:
        checker = shutil.which(args.checker)
        if checker is None:
            raise LogosProofError(f"cannot find Rust checker {args.checker!r}")
        from logos._source_binding import _read_binding

        binding = _read_binding(str(args.source), args.entry)
        if args.action == "certify":
            _, payload, artifact_bytes_ = _savings_evidence(args.source, args.entry)
            summary = _replay_strict(checker, artifact_bytes_)
            if _digest(args.source.read_bytes()) != binding.digest:
                raise LogosProofError("source changed during certification")
            receipt = {
                "format": _FORMAT,
                "settings": {"entry": args.entry},
                "source_sha256": binding.digest,
                "toolchain": _merge_toolchain(checker),
                "proof_sha256": _digest(_encode(payload)),
                "artifact": payload,
            }
            args.evidence.write_bytes(_encode(receipt) + b"\n")
        else:
            receipt = json.loads(args.evidence.read_bytes())
            if receipt["format"] != _FORMAT or receipt["settings"] != {"entry": args.entry}:
                raise LogosProofError("source evidence refers to a different entry point")
            if receipt["source_sha256"] != binding.digest:
                raise LogosProofError("source changed since certification")
            if receipt["toolchain"] != _merge_toolchain(checker):
                raise LogosProofError("source evidence requires a different frontend or checker build")
            if receipt["proof_sha256"] != _digest(_encode(receipt["artifact"])):
                raise LogosProofError("the portable evidence was edited")
            _, payload, _ = _savings_evidence(args.source, args.entry, prove=False)
            if _merge_payload(receipt["artifact"]) != _merge_payload(payload):
                raise LogosProofError("portable program and contract differ from the current source translation")
            summary = _replay_strict(checker, _encode(receipt["artifact"]))
            if _digest(args.source.read_bytes()) != binding.digest:
                raise LogosProofError("source changed during replay")
    except (LogosContractError, LogosProofError, ProofSearchError, OSError, KeyError,
            ValueError, TypeError, subprocess.CalledProcessError) as error:
        print(f"Inconclusive: {error}", file=sys.stderr)
        return 1
    print(f"Certified {args.entry} returned count from the source")
    print(summary, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
