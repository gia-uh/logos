"""Check the finite row/column equivalence of the triangular count."""
import shutil
import subprocess

import pytest

import logos
from logos._triangle_equivalence import _equivalence


FACTORS = (1, 2)
NAMES = (
    "colmajor_zero",
    "column_increment",
    "rectangle_fubini",
    "rowsum_agrees_row",
    "column_triangle_increment",
    "triangle_row_column",
)


def _theorems(factor):
    return {theorem.name: theorem for theorem in _equivalence(factor=factor)}


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize("factor", FACTORS)
@pytest.mark.parametrize("name", NAMES)
def test_row_column_laws_replay_strictly(tmp_path, factor, name):
    theorem = _theorems(factor)[name]
    theorem.check()
    path = tmp_path / f"{theorem.name}-{factor}.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], capture_output=True, text=True)
    assert checked.returncode == 0, checked.stderr
    assert "Verified with 0 custom axioms" in checked.stdout


@pytest.mark.parametrize("factor", FACTORS)
@pytest.mark.parametrize(
    "values",
    [[], [3], [3, 1, 2, 4], [5, 4, 3, 2, 1], [2, 8, 1, 7, 3, 6], [4, 4, 2, 2, 8, 8]],
)
def test_row_major_equals_column_major(factor, values):
    size = len(values)
    row_major = sum(
        values[i] > factor * values[j]
        for j in range(size) for i in range(j)
    )
    column_major = sum(
        values[i] > factor * values[j]
        for i in range(size) for j in range(i + 1, size)
    )
    assert row_major == column_major


@pytest.mark.parametrize("factor", FACTORS)
def test_rectangle_swaps_the_two_sums(factor):
    values = [9, 2, 7, 1, 8, 3, 6]
    for height in range(len(values) + 1):
        for width in range(len(values) + 1):
            by_rows = sum(
                values[i] > factor * values[j]
                for j in range(width) for i in range(height)
            )
            by_columns = sum(
                values[i] > factor * values[j]
                for i in range(height) for j in range(width)
            )
            assert by_rows == by_columns
