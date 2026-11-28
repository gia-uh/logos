"""Check slice transport and the composed triangular count identity."""
import shutil
import subprocess

import pytest

import logos
from logos._triangle_transport import _transport


FACTORS = (1, 2)
NAMES = (
    "row_agrees_total",
    "total_slice_stable",
    "prefix_slice_stable",
    "triangle_right_transport",
    "triangle_compose",
)


def _theorems(factor):
    return {theorem.name: theorem for theorem in _transport(factor=factor)}


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize("factor", FACTORS)
@pytest.mark.parametrize("name", NAMES)
def test_transport_laws_replay_strictly(tmp_path, factor, name):
    theorem = _theorems(factor)[name]
    theorem.check()
    path = tmp_path / f"{theorem.name}-{factor}.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], capture_output=True, text=True)
    assert checked.returncode == 0, checked.stderr
    assert "Verified with 0 custom axioms" in checked.stdout


def _right_triangle(values, factor, cut, count):
    return sum(
        values[i] > factor * values[j]
        for j in range(cut, cut + count) for i in range(cut, j)
    )


def _slice_triangle(values, factor, cut, count):
    part = values[cut:cut + count]
    return sum(
        part[i] > factor * part[j]
        for j in range(len(part)) for i in range(j)
    )


@pytest.mark.parametrize("factor", FACTORS)
@pytest.mark.parametrize("values", [[], [3], [3, 1, 2, 4], [5, 4, 3, 2, 1], [2, 8, 1, 7, 3, 6]])
def test_right_half_equals_the_slice_triangle(factor, values):
    size = len(values)
    for cut in range(size + 1):
        for count in range(size - cut + 1):
            assert _right_triangle(values, factor, cut, count) == _slice_triangle(
                values, factor, cut, count
            )


@pytest.mark.parametrize("factor", FACTORS)
@pytest.mark.parametrize("values", [[], [3], [3, 1, 2, 4], [5, 4, 3, 2, 1], [2, 8, 1, 7, 3, 6]])
def test_composed_identity_matches_the_direct_split(factor, values):
    size = len(values)
    for cut in range(size + 1):
        count = size - cut
        total = sum(
            values[i] > factor * values[j]
            for j in range(size) for i in range(j)
        )
        left = sum(
            values[i] > factor * values[j]
            for j in range(cut) for i in range(j)
        )
        cross = sum(
            values[i] > factor * values[j]
            for j in range(cut, size) for i in range(cut)
        )
        part = values[cut:size]
        right = sum(
            part[i] > factor * part[j]
            for j in range(len(part)) for i in range(j)
        )
        assert total == left + cross + right
