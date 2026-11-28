"""Check the triangular cut decomposition for both comparison factors."""
import shutil
import subprocess

import pytest

import logos
from logos._triangle_split import _triangle_split


FACTORS = (1, 2)
CUT_KINDS = ("triangle_split", "split_at_start", "split_at_end", "split_interior")


def _theorems(factor):
    _, _, _, _, general, start, end, interior = _triangle_split(factor=factor)
    return {theorem.name: theorem for theorem in (general, start, end, interior)}


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize("factor", FACTORS)
@pytest.mark.parametrize("kind", CUT_KINDS)
def test_triangle_cut_decomposition_replays_strictly(tmp_path, factor, kind):
    theorem = _theorems(factor)[kind]
    theorem.check()
    path = tmp_path / f"{theorem.name}.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], capture_output=True, text=True)
    assert checked.returncode == 0, checked.stderr
    assert "Verified with 0 custom axioms" in checked.stdout


def _split_counts(values, factor, cut):
    size = len(values)
    left = sum(
        values[i] > factor * values[j]
        for j in range(cut) for i in range(j)
    )
    cross = sum(
        values[i] > factor * values[j]
        for j in range(cut, size) for i in range(cut)
    )
    right = sum(
        values[i] > factor * values[j]
        for j in range(cut, size) for i in range(cut, j)
    )
    total = sum(
        values[i] > factor * values[j]
        for j in range(size) for i in range(j)
    )
    return total, left, cross, right


@pytest.mark.parametrize("factor", FACTORS)
@pytest.mark.parametrize("values", [[], [3], [3, 1, 2, 4], [5, 4, 3, 2, 1], [2, 8, 1, 7, 3, 6]])
def test_cut_decomposition_holds_on_boundary_and_interior_cuts(factor, values):
    size = len(values)
    for cut in sorted({0, 1, size // 2, max(0, size - 1), size}):
        total, left, cross, right = _split_counts(values, factor, cut)
        assert total == left + cross + right, (factor, values, cut)
