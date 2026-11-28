"""Strict replay of nested range semantics on statically bound source."""
import shutil
import subprocess

import pytest

from logos import length
from logos._integer_source import _LoopTerms, _lower_integer_source
from logos.contracts import LogosContractError
from logos.declarative import program_statement
from logos.expr import Lit
from logos.kernel import ProgramRef
from logos.portable import artifact_bytes
from logos.proofs import build_program_obligations


NESTED = """\
def example(xs):
    for i in range(len(xs)):
        for j in range(i):
            if xs[j] > xs[i]:
                pass
    return len(xs)
"""


def outer(variables, index, first, limit, active_indices):
    return (first == 0) & (limit == length(variables["xs"])) & (0 <= index) & (index <= limit)


def inner(variables, index, first, limit, active_indices):
    i = variables["i"]
    return (first == 0) & (limit == i) & (0 <= index) & (index <= limit) & (
        i < length(variables["xs"])
    )


def variant(variables, index, first, limit, active_indices):
    return limit - index


def lower(tmp_path, source):
    path = tmp_path / "input.py"
    path.write_text(source)
    return _lower_integer_source(
        path, "example", lambda xs: Lit(0) == 0,
        lambda xs, result: result == length(xs),
        (_LoopTerms(outer, variant), _LoopTerms(inner, variant)),
    )


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
def test_nested_range_loops_replay_strictly(tmp_path):
    _, program = lower(tmp_path, NESTED)
    program.obligations = build_program_obligations(program)
    statement = program_statement(program)
    path = tmp_path / "nested.logos"
    path.write_bytes(artifact_bytes(program.name, statement, (), ProgramRef(program, statement)))
    result = subprocess.run(["logos", "check", "--strict", path], capture_output=True, text=True)
    assert result.returncode == 0, result.stderr
    assert "Verified with 0 custom axioms" in result.stdout


def test_an_index_that_escapes_its_loop_is_unsupported(tmp_path):
    with pytest.raises(LogosContractError, match="only available within their loop body"):
        lower(tmp_path, NESTED.replace("return len(xs)", "return i"))
