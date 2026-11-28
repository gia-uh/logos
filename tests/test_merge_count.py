"""Replay the checked indicator and cross-row count lemmas strictly."""
import shutil
import subprocess

import pytest

from logos._merge_count import _merge_count_lemmas


NAMES = (
    "weight_zero", "weight_one", "cross_row_count", "cross_row_zero",
    "rowmajor_tail_zero", "merge_exit_count",
)


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize("name", NAMES)
def test_count_lemmas_replay_strictly(tmp_path, name):
    import logos

    theorems = {theorem.name: theorem for theorem in _merge_count_lemmas()}
    theorem = theorems[name]
    theorem.check()
    path = tmp_path / f"{theorem.name}.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], capture_output=True, text=True)
    assert checked.returncode == 0, checked.stderr
    assert "Verified with 0 custom axioms" in checked.stdout


def test_cross_row_count_matches_the_finite_block():
    """The block added when taking a right head is the count above it."""
    left = [1, 2, 5, 9]
    right = [3, 4]
    i = 2
    j = 1
    assert all(left[p] <= right[j] for p in range(i))
    assert right[j] < left[i]
    assert sum(value > right[j] for value in left) == len(left) - i
