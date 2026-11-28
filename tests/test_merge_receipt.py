"""Certify and replay the source-bound returned count of the savings merge."""
import shutil
from pathlib import Path

import pytest

from logos.merge_counts import _main


SOURCE = Path(__file__).parent / "fixtures" / "source_binding" / "counting.py"


def _arguments(source, evidence, checker):
    return [
        str(source), str(evidence), "--entry", "savings_merge",
        "--checker", str(checker),
    ]


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
def test_savings_merge_returned_count_receipt(tmp_path, capsys):
    real = shutil.which("logos")
    wrapper = tmp_path / "checker.sh"
    wrapper.write_text(f'#!/bin/sh\nexec "{real}" "$@"\n')
    wrapper.chmod(0o755)
    source = tmp_path / "counting.py"
    source.write_text(SOURCE.read_text())
    evidence = tmp_path / "proof.json"
    arguments = _arguments(source, evidence, wrapper)

    assert _main(["certify", *arguments]) == 0
    capsys.readouterr()
    assert _main(["replay", *arguments]) == 0
    assert "Certified savings_merge returned count" in capsys.readouterr().out

    edited = tmp_path / "counting-edited.py"
    edited.write_text(source.read_text().replace(
        "            across += len(left) - i",
        "            across += len(left) - i - 1",
    ))
    assert edited.read_text() != source.read_text()
    assert _main(["replay", *_arguments(edited, evidence, wrapper)]) == 1
    assert "source changed since certification" in capsys.readouterr().err
