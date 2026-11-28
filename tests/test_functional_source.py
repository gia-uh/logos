"""Strict source replay for a recursive tuple-returning helper."""
import shutil
import subprocess

import pytest

from logos._functional_source import _FunctionTerms, _lower_functional_source
from logos._sequence_proof import _prove_functional_program
from logos.declarative import program_statement
from logos.expr import Lit
from logos.kernel import ProgramRef
from logos.portable import artifact_bytes
from logos.sequence import _first, _second, length


SOURCE = """\
def entry(values):
    def visit(part):
        if len(part) < 1:
            return part, 0
        tail, before = visit(part[1:])
        combined = []
        combined.append(part[0])
        combined.extend(tail)
        return combined, before + 1
    copy, count = visit(values)
    return count
"""


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
def test_measured_recursion_replays_strictly(tmp_path):
    source = tmp_path / "count.py"
    source.write_text(SOURCE)
    always = lambda xs: Lit(0) == 0
    contracts = {
        "entry": _FunctionTerms(always, lambda xs, result: result == length(xs)),
        "entry.visit": _FunctionTerms(always, lambda xs, result: _second(result) == length(xs), measure=length),
    }
    _, entry, programs = _lower_functional_source(source, "entry", contracts)
    for program in reversed(programs):
        _prove_functional_program(program)
    statement = program_statement(entry)
    evidence = tmp_path / "proof.logos"
    evidence.write_bytes(artifact_bytes(entry.name, statement, (), ProgramRef(entry, statement)))
    checked = subprocess.run(["logos", "check", "--strict", evidence], capture_output=True, text=True)
    assert checked.returncode == 0, checked.stderr
    assert "Verified with 0 custom axioms" in checked.stdout


def _always(*args):
    return Lit(0) == 0


def _merge_pointers(variables, cursor):
    left = length(variables["left"])
    right = length(variables["right"])
    i, j = variables["i"], variables["j"]
    return ((0 <= i) & (i <= left) & (0 <= j) & (j <= right)
            & (length(variables["merged"]) == i + j)), left - i + right - j


def _threshold_outer(variables, cursor):
    left = length(variables["left"])
    right = length(variables["right"])
    j = variables["j"]
    return (0 <= cursor) & (cursor <= left) & (0 <= j) & (j <= right), left - cursor


def _threshold_inner(variables, cursor):
    right = length(variables["right"])
    j = variables["j"]
    return (0 <= j) & (j <= right), right - j


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize("entry", ["savings_merge", "panel_merge"])
def test_half_recursive_controls_terminate_and_preserve_length(tmp_path, entry):
    from pathlib import Path

    source = Path(__file__).parent / "fixtures" / "source_binding" / "counting.py"
    if entry == "savings_merge":
        contracts = {
            entry: _FunctionTerms(_always, _always),
            "sorted_savings": _FunctionTerms(_always, lambda xs, result: length(_first(result)) == length(xs), measure=length),
            "combine_savings": _FunctionTerms(
                _always, lambda left, right, result: length(_first(result)) == length(left) + length(right),
                (_merge_pointers,),
            ),
        }
    else:
        contracts = {
            entry: _FunctionTerms(_always, _always),
            "panel_merge.visit": _FunctionTerms(
                _always, lambda xs, result: length(_first(result)) == length(xs),
                (_threshold_outer, _threshold_inner, _merge_pointers), measure=length,
            ),
        }
    _, program, programs = _lower_functional_source(source, entry, contracts)
    for dependency in reversed(programs):
        _prove_functional_program(dependency)
    statement = program_statement(program)
    evidence = tmp_path / "termination.logos"
    evidence.write_bytes(artifact_bytes(program.name, statement, (), ProgramRef(program, statement)))
    checked = subprocess.run(["logos", "check", "--strict", evidence], capture_output=True, text=True)
    assert checked.returncode == 0, checked.stderr
    assert "Verified with 0 custom axioms" in checked.stdout


def test_nested_helper_edit_changes_the_typed_program_and_the_panel_count(tmp_path):
    from pathlib import Path

    from logos.pair_counts import _evidence, _semantic_payload

    fixture = Path(__file__).parent / "fixtures" / "source_binding" / "counting.py"
    original = fixture.read_text()
    mutated = original.replace("            count += j", "            count += j - 1")
    assert original != mutated
    submission = tmp_path / "control.py"
    contracts = {
        "panel_merge": _FunctionTerms(_always, _always),
        "panel_merge.visit": _FunctionTerms(_always, _always,
                                            (_threshold_outer, _threshold_inner, _merge_pointers), measure=length),
    }
    submission.write_text(original)
    binding, program, _ = _lower_functional_source(submission, "panel_merge", contracts)
    submission.write_text(mutated)
    edited, replacement, _ = _lower_functional_source(submission, "panel_merge", contracts)
    assert edited.digest != binding.digest
    assert _semantic_payload(_evidence(program)) != _semantic_payload(_evidence(replacement))

    values = [3, 1, 2, 4]
    assert sorted(values) == list(range(1, len(values) + 1))
    expected = sum(a > 2 * b for j, b in enumerate(values) for a in values[:j])
    namespace = {}
    exec(compile(mutated, str(submission), "exec"), namespace)
    assert expected == 1
    assert namespace["panel_merge"](list(values)) == -3
