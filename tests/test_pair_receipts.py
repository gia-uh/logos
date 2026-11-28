"""Reject stale toolchain helpers when replaying a source-bound receipt."""
import shutil
from pathlib import Path

import pytest

from logos.pair_counts import _main


SOURCE = Path(__file__).parent / "fixtures" / "source_binding" / "counting.py"


def _arguments(source, evidence, checker):
    return [
        str(source), str(evidence), "--entry", "savings_pairs",
        "--variant", "savings", "--outer", "right", "--accumulator", "count",
        "--checker", str(checker),
    ]


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
def test_replay_rejects_a_stale_checker_helper(tmp_path, capsys):
    real = shutil.which("logos")
    wrapper = tmp_path / "checker.sh"
    wrapper.write_text(f'#!/bin/sh\nexec "{real}" "$@"\n')
    wrapper.chmod(0o755)
    source = tmp_path / "counting.py"
    source.write_text(SOURCE.read_text())
    evidence = tmp_path / "proof.json"
    arguments = _arguments(source, evidence, wrapper)

    assert _main(["certify", *arguments]) == 0
    assert _main(["replay", *arguments]) == 0

    wrapper.write_text(wrapper.read_text() + "# a stale helper edit\n")
    assert _main(["replay", *arguments]) == 1
    assert "requires a different frontend or checker build" in capsys.readouterr().err
