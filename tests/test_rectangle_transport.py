"""Replay the checked rectangular transport laws strictly."""
import shutil
import subprocess

import pytest

import logos
from logos._rectangle_transport import _rectangle_laws


NAMES = (
    "indicator_complement",
    "row_complement",
    "rowsum_agrees_rank",
    "colsum_agrees_row",
    "colmajor_zero",
    "column_increment",
    "rectangle_fubini",
    "left_transport",
    "right_transport",
    "rectangle_transport",
)


def _theorems():
    return {theorem.name: theorem for theorem in _rectangle_laws()}


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize("name", NAMES)
def test_rectangle_laws_replay_strictly(tmp_path, name):
    theorem = _theorems()[name]
    theorem.check()
    path = tmp_path / f"{theorem.name}.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], capture_output=True, text=True)
    assert checked.returncode == 0, checked.stderr
    assert "Verified with 0 custom axioms" in checked.stdout


def _rectangle(left, right, factor):
    return sum(x > factor * y for x in left for y in right)


@pytest.mark.parametrize("factor", [1, 2])
@pytest.mark.parametrize(
    ("left", "right"),
    [
        ([], []),
        ([3], [1]),
        ([3, 1, 2, 4], [9, 2, 7, 1]),
        ([5, 4, 3, 2, 1], [2, 8, 1, 7, 3, 6]),
        ([4, 4, 2, 2, 8, 8], [1, 1, 9, 9]),
    ],
)
def test_rectangle_is_symmetric_under_permutations_without_sortedness(factor, left, right):
    # Neither side is sorted, so this checks the transport premise rather than
    # an ordering argument.
    left_permuted = list(reversed(left))
    right_permuted = list(reversed(right))
    expected = _rectangle(left, right, factor)
    assert _rectangle(left_permuted, right, factor) == expected
    assert _rectangle(left, right_permuted, factor) == expected
    assert _rectangle(left_permuted, right_permuted, factor) == expected


@pytest.mark.parametrize("x", [1, 2, 3, 4, 5, 6, 7, 8, 9, 2 * 3, 2 * 4 + 1])
@pytest.mark.parametrize("factor", [1, 2])
def test_complement_threshold_is_exact_at_the_strict_boundary(x, factor):
    for y in range(1, 12):
        threshold = (x - 1) // factor
        assert (x > factor * y) + (y > threshold) == 1


def test_transport_states_rank_conservation_and_not_sortedness():
    theorem = _theorems()["rectangle_transport"]
    statement = str(theorem.statement)
    assert statement.count("rectangle_rank") >= 4
    assert "Sorted" not in statement
    assert "rectangle_colmajor" in statement
