"""Replay the source-bound sortedness contract of the two merge programs."""
import shutil
import subprocess

import pytest

from logos._functional_source import _FunctionTerms, _lower_functional_source
from logos._merge_contract import (
    lower_start,
    merge_bounds,
    merge_invariant,
    merge_variant,
    ordered,
    prefix_start,
)
from logos._merge_lemmas import _merge_lemmas
from logos._merge_order import _merge_order
from logos._order_tactic import merge_search_class
from logos._sequence_proof import _prove_functional_program
from logos.declarative import program_statement
from logos.expr import Lit
from logos.kernel import ProgramRef
from logos.portable import artifact_bytes
from logos.sequence import _first, length


SOURCE = "tests/fixtures/source_binding/counting.py"

ORDER_LEMMAS = (
    "append_ordered", "concat_ordered", "slice_ordered", "ordered_short",
    "concat_ordered_at", "append_ordered_at",
)
MERGE_LEMMAS = (
    "append_prefix_after", "append_prefix_keep", "advance_lower",
    "advance_lower_right", "le_of_not_le", "finish_ordered",
)


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize("name", ORDER_LEMMAS + MERGE_LEMMAS)
def test_order_and_prefix_lemmas_replay_strictly(tmp_path, name):
    import logos

    theorems = {theorem.name: theorem for theorem in (*_merge_order(), *_merge_lemmas())}
    theorem = theorems[name]
    theorem.check()
    path = tmp_path / f"{theorem.name}.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], capture_output=True, text=True)
    assert checked.returncode == 0, checked.stderr
    assert "Verified with 0 custom axioms" in checked.stdout


def _always(*args):
    return Lit(0) == 0


def _sorted_output(xs, result):
    output = _first(result)
    return ordered(length(output), output)


def _sorted_merge(left, right, result):
    output = _first(result)
    return ordered(length(output), output)


def _sorted_contracts(invariant):
    def loop(variables, cursor):
        left, right, merged = variables["left"], variables["right"], variables["merged"]
        i, j = variables["i"], variables["j"]
        return invariant(left, right, merged, i, j), merge_variant(left, right, i, j)

    return {
        "savings_merge": _FunctionTerms(_always, _always),
        "sorted_savings": _FunctionTerms(_always, _sorted_output, measure=length),
        "combine_savings": _FunctionTerms(
            lambda left, right: ordered(length(left), left) & ordered(length(right), right),
            _sorted_merge,
            (loop,),
        ),
    }


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
def test_savings_merge_sortedness_replays_strictly(tmp_path):
    _, entry, programs = _lower_functional_source(
        SOURCE, "savings_merge", _sorted_contracts(merge_invariant)
    )
    for program in reversed(programs):
        _prove_functional_program(program, search=merge_search_class())
    statement = program_statement(entry)
    path = tmp_path / "sorted.logos"
    path.write_bytes(artifact_bytes(
        entry.name, statement, (), ProgramRef(entry, statement), refresh_lemmas=True,
    ))
    checked = subprocess.run(["logos", "check", "--strict", path], capture_output=True, text=True)
    assert checked.returncode == 0, checked.stderr
    assert "Verified with 0 custom axioms" in checked.stdout


def _without_left_bound(left, right, merged, i, j):
    """The invariant with the emitted-prefix bound into the left input removed."""
    return (
        merge_bounds(left, right, merged, i, j)
        & ordered(length(left), left)
        & ordered(length(right), right)
        & ordered(length(merged), merged)
        & prefix_start(merged, right, j)
        & lower_start(left, right, i, j)
    )


def _without_right_order(left, right, merged, i, j):
    """The invariant with the right input's order removed."""
    return (
        merge_bounds(left, right, merged, i, j)
        & ordered(length(left), left)
        & ordered(length(merged), merged)
        & prefix_start(merged, left, i)
        & prefix_start(merged, right, j)
        & lower_start(left, right, i, j)
    )


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
def test_removing_the_left_prefix_bound_breaks_the_merge_step():
    from logos.proofs import ProofSearchError, verification_conditions

    _, _, programs = _lower_functional_source(
        SOURCE, "savings_merge", _sorted_contracts(_without_left_bound)
    )
    program = next(item for item in programs if item.name == "combine_savings")
    with pytest.raises(ProofSearchError, match="singleton"):
        merge_search_class()().prove(verification_conditions(program)["loop0.preserve"], [])


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
def test_removing_the_right_input_order_breaks_the_merge_step():
    from logos.proofs import ProofSearchError, verification_conditions

    _, _, programs = _lower_functional_source(
        SOURCE, "savings_merge", _sorted_contracts(_without_right_order)
    )
    program = next(item for item in programs if item.name == "combine_savings")
    with pytest.raises(ProofSearchError):
        merge_search_class()().prove(verification_conditions(program)["loop0.preserve"], [])
