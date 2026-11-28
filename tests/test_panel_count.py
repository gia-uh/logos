"""Replay the checked panel threshold-scan lemmas strictly."""
import shutil
import subprocess

import pytest

import logos
from logos._panel_count import _panel_count_lemmas


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize("theorem", _panel_count_lemmas(), ids=lambda item: item.name)
def test_panel_count_lemmas_replay_strictly(tmp_path, theorem):
    theorem.check()
    path = tmp_path / f"{theorem.name}.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path],
                             capture_output=True, text=True)
    assert checked.returncode == 0, checked.stderr
    assert "Verified with 0 custom axioms" in checked.stdout
