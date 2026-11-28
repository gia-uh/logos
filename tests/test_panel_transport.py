"""Replay the checked factor-two panel transfer laws strictly."""
import shutil
import subprocess

import pytest

import logos
from logos._panel_transport import _panel_laws


NAMES = (
    "row2_complement",
    "rowsum2_agrees_rank1",
    "colsum2_agrees_row2",
    "colmajor2_zero",
    "column2_increment",
    "panel_fubini",
    "panel_left_transport",
    "panel_right_transport",
    "panel_rectangle_transport",
)


def _theorems():
    return {theorem.name: theorem for theorem in _panel_laws()}


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize("name", NAMES)
def test_panel_laws_replay_strictly(tmp_path, name):
    theorem = _theorems()[name]
    theorem.check()
    path = tmp_path / f"{theorem.name}.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], capture_output=True, text=True)
    assert checked.returncode == 0, checked.stderr
    assert "Verified with 0 custom axioms" in checked.stdout


def _panel_rectangle(left, right):
    return sum(x > 2 * y for x in left for y in right)


@pytest.mark.parametrize(
    ("left", "right"),
    [
        ([], []),
        ([3], [1]),
        ([2, 3, 1, 4], [2, 1, 3]),
        ([5, 4, 3, 2, 1], [2, 8, 1, 7, 3, 6]),
        ([6, 4, 2, 8], [1, 2, 3, 4]),
    ],
)
def test_panel_rectangle_is_permutation_invariant_without_sortedness(left, right):
    expected = _panel_rectangle(left, right)
    assert _panel_rectangle(list(reversed(left)), right) == expected
    assert _panel_rectangle(left, list(reversed(right))) == expected
    assert _panel_rectangle(list(reversed(left)), list(reversed(right))) == expected


@pytest.mark.parametrize("x", [1, 2, 3, 4, 5, 6, 7, 8, 9, 2 * 3, 2 * 4 + 1])
def test_panel_complement_is_exact_at_the_strict_boundary(x):
    for y in range(1, 12):
        assert (x > 2 * y) + (2 * y > x - 1) == 1
