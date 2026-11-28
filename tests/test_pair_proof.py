"""Strictly prove source-bound triangular enumeration for both comparators."""
import shutil
import subprocess
from pathlib import Path

import pytest

from logos._pair_contract import _pair_program
from logos._pair_proof import _prove_pair_program
from logos.declarative import program_statement
from logos.kernel import ProgramRef
from logos.portable import artifact_bytes


SOURCE = Path(__file__).parent / "fixtures" / "source_binding" / "counting.py"


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize(("variant", "orientation"), [("savings", "right"), ("panel", "left")])
def test_certifies_the_actual_nested_range_source(tmp_path, variant, orientation):
    _, program = _pair_program(SOURCE, f"{variant}_pairs", variant=variant,
                               orientation=orientation, accumulator="count")
    _prove_pair_program(program)
    statement = program_statement(program)
    path = tmp_path / "pairs.logos"
    path.write_bytes(artifact_bytes(program.name, statement, (), ProgramRef(program, statement)))
    result = subprocess.run(["logos", "check", "--strict", path], capture_output=True, text=True)
    assert result.returncode == 0, result.stderr
    assert "Verified with 0 custom axioms" in result.stdout


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize(
    ("variant", "orientation", "old", "new", "values", "expected", "observed"),
    [
        ("savings", "right", "values[start] > values[end]", "values[start] >= values[end]", [1, 1], 0, 1),
        ("panel", "left", "values[start] > 2 * values[end]", "values[start] >= 2 * values[end]", [2, 1], 0, 1),
    ],
)
def test_replay_rejects_an_edited_source_even_with_an_updated_hash(
        tmp_path, capsys, variant, orientation, old, new, values, expected, observed):
    import hashlib
    import json

    from logos.pair_counts import _main

    text = SOURCE.read_text()
    source = tmp_path / "source.py"
    evidence = tmp_path / "proof.json"
    source.write_text(text)
    entry = f"{variant}_pairs"
    args = [str(source), str(evidence), "--entry", entry, "--variant", variant,
            "--outer", orientation, "--accumulator", "count"]
    assert _main(["certify", *args]) == 0
    assert _main(["replay", *args]) == 0

    mutated = text.replace(old, new)
    source.write_text(mutated)
    assert _main(["replay", *args]) == 1
    assert "source changed since certification" in capsys.readouterr().err
    receipt = json.loads(evidence.read_bytes())
    receipt["source_sha256"] = hashlib.sha256(source.read_bytes()).hexdigest()
    evidence.write_text(json.dumps(receipt))
    assert _main(["replay", *args]) == 1
    assert "differ from the current source translation" in capsys.readouterr().err
    assert _main(["certify", *args]) == 1
    assert "Inconclusive:" in capsys.readouterr().err

    factor = 1 if variant == "savings" else 2
    oracle = sum(a > factor * b for index, b in enumerate(values) for a in values[:index])
    namespace = {}
    exec(compile(mutated, str(source), "exec"), namespace)
    assert oracle == expected
    assert namespace[entry](list(values)) == observed


def test_merge_is_reported_inconclusive_by_the_pair_command(tmp_path, capsys):
    from logos.pair_counts import _main

    if shutil.which("logos") is None:
        pytest.skip("install the Rust checker")
    evidence = tmp_path / "proof.json"
    result = _main(["certify", str(SOURCE), str(evidence), "--entry", "panel_merge",
                    "--variant", "panel", "--outer", "left", "--accumulator", "count"])
    assert result == 1
    assert "integer source fragment cannot call user helpers" in capsys.readouterr().err
    assert not evidence.exists()
