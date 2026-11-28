"""Replay the explicit bounded-order merge lemmas strictly."""
import shutil
import subprocess

import pytest

import logos
from logos._merge_order import _merge_order


NAMES = ("append_ordered", "concat_ordered")


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize("name", NAMES)
def test_merge_order_lemmas_replay_strictly(tmp_path, name):
    theorems = {theorem.name: theorem for theorem in _merge_order()}
    theorem = theorems[name]
    theorem.check()
    path = tmp_path / f"{theorem.name}.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], capture_output=True, text=True)
    assert checked.returncode == 0, checked.stderr
    assert "Verified with 0 custom axioms" in checked.stdout


def _ordered(values):
    return all(values[i] <= values[j] for i in range(len(values)) for j in range(i + 1, len(values)))


def test_append_ordered_matches_the_finite_contract():
    prefix = [1, 2, 4]
    x = 9
    assert _ordered(prefix) and all(value <= x for value in prefix)
    assert _ordered(prefix + [x])


def test_concat_ordered_matches_the_finite_contract():
    prefix = [1, 2, 4]
    suffix = [5, 6, 9]
    assert _ordered(prefix) and _ordered(suffix)
    assert all(a <= b for a in prefix for b in suffix)
    assert _ordered(prefix + suffix)
