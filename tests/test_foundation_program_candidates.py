import copy
import json
import os
from pathlib import Path

import pytest

from logos.foundation_v2.program_candidates import _replay_source_vc, _validated_savings_archive
from logos.foundation_v2.receipts import _ObligationReplayError, _check_regenerated_claim


@pytest.fixture
def native(tmp_path):
    checker = os.environ.get("LOGOS_FOUNDATION_CHECKER")
    if checker is None:
        pytest.skip("set LOGOS_FOUNDATION_CHECKER to the installed foundation checker")
    pytest.importorskip("logos.foundation_v2.legacy_math")
    pytest.importorskip("logos.foundation_v2.arithmetic_induction")
    return {"checker": Path(checker), "cwd": tmp_path}


def test_parameterized_recursor_step_is_checked(native):
    from logos.foundation_v2.program_evidence import _program_translator

    def bound(index):
        return {"tag": "bound", "index": index}

    def integer(value):
        return {"tag": "int", "value": str(value)}

    def binary(tag, left, right):
        return {"tag": tag, "left": left, "right": right}

    def call(argument):
        return {"tag": "app", "id": "f1", "args": [argument, bound(1)]}

    def forall(tag, name, body):
        return {"tag": tag, "name": name, "sort": "int", "body": body}

    # For every parameter p and every nonnegative n, this recurrence
    # satisfies f(n + 1, p) = p.
    premise = {"tag": "not", "operand": binary("lt", bound(0), integer(0))}
    conclusion = binary("eq", call(binary("add", bound(0), integer(1))), bound(1))
    target = forall("forall", "p", forall("forall", "n", binary("implies", premise, conclusion)))
    step = {"tag": "recursor_step", "id": "f1", "argument": bound(0), "parameters": [bound(1)],
            "proof": {"tag": "hyp_ref", "binder": "nonnegative"}}
    body = {"tag": "implies_intro", "premise": premise, "binder": "nonnegative", "body": step}
    bundle = {
        "name": "fixed_parameter_step", "format": "logos-proof-v1", "theory": "logos-core-v1",
        "declarations": [], "custom_axioms": [], "lemmas": [], "target": target,
        "functions": [{"id": "f1", "name": "fixed", "params": ["int", "int"], "result": "int",
                       "recursor": {"base": bound(0), "step": bound(2)}}],
        "proof": forall("forall_intro", "p", forall("forall_intro", "n", body)),
    }
    artifact = _program_translator().translate(bundle)
    receipt = _check_regenerated_claim(artifact, artifact, **native)
    assert json.loads(receipt.judgment_json)["assumptions"] == []

    step["parameters"] = [bound(0)]
    mutant = _program_translator().translate(bundle)
    with pytest.raises(_ObligationReplayError, match="type mismatch"):
        _check_regenerated_claim(mutant, mutant, **native)


def test_source_vc_replay_rejects_changed_goal_environment_and_body(native, tmp_path):
    directory = os.environ.get("LOGOS_SAVINGS_CANDIDATE_EVIDENCE")
    inputs = os.environ.get("LOGOS_SAVINGS_REGENERATED_INPUTS")
    if directory is None or inputs is None:
        pytest.skip("set the frozen evidence directory and regenerated savings VC input file")
    directory = Path(directory)
    source = directory / "counting.py"
    legacy = directory / "savings-artifact.logos"
    archive = _validated_savings_archive(source, legacy)
    inventory = Path(__file__).parent / "fixtures/foundation_savings_vcs.json"
    rows = json.loads(Path(inputs).read_bytes())
    index = json.loads(inventory.read_bytes())["rows"]
    query = {("sorted_savings", "recursive.measure_nonnegative"), ("savings_merge", "call0.requires")}
    for row, expected in zip(rows, index, strict=True):
        if (row["program"], row["obligation"]) not in query:
            continue
        checked = _replay_source_vc(row, expected, archive, **native)
        assert json.loads(checked.judgment_json)["assumptions"] == []
        _replay_source_vc(row, expected, archive, artifact=checked.artifact, **native)
        unrelated = copy.deepcopy(row)
        unrelated["input"]["target"] = {"tag": "false"}
        with pytest.raises(ValueError, match="source VC differs"):
            _replay_source_vc(unrelated, expected, archive, **native)
        candidate = json.loads(checked.artifact)
        target = next(entry for entry in candidate["declarations"] if entry["id"] == candidate["target"])
        candidate["program_ref"] += "/mutated"
        with pytest.raises(_ObligationReplayError, match="environment differs"):
            _replay_source_vc(row, expected, archive, artifact=json.dumps(candidate).encode(), **native)
        candidate["program_ref"] = json.loads(checked.artifact)["program_ref"]
        target["body"] = {"tag": "global", "id": "nonexistent"}
        with pytest.raises(_ObligationReplayError, match="checker exited 1"):
            _replay_source_vc(row, expected, archive, artifact=json.dumps(candidate).encode(), **native)
        query.remove((row["program"], row["obligation"]))
    assert not query

    mutant = tmp_path / "counting.py"
    mutant.write_bytes(source.read_bytes() + b"\n")
    with pytest.raises(ValueError, match="source digest differs"):
        _validated_savings_archive(mutant, legacy)


def test_first_or_zero_replays_the_exact_historical_target(native, tmp_path, monkeypatch):
    from book.examples.declarative_calls import first_or_zero
    from logos.foundation_v2.program_first_or_zero import _replay_first_or_zero

    archive = os.environ.get("LOGOS_FIRST_OR_ZERO_ARCHIVE")
    if archive is None:
        pytest.skip("set LOGOS_FIRST_OR_ZERO_ARCHIVE to frozen row 62")
    archive = Path(archive)
    checked = _replay_first_or_zero(first_or_zero, archive, **native)
    judgment = json.loads(checked.judgment_json)
    assert judgment["target"] == "exact_first_or_zero"
    assert judgment["assumptions"] == []
    raw = archive.read_bytes()
    assert _replay_first_or_zero(first_or_zero, raw, artifact=checked.artifact, **native) == checked
    with pytest.raises(ValueError, match="archive differs"):
        _replay_first_or_zero(first_or_zero, raw + b"\n", **native)

    candidate = json.loads(checked.artifact)
    target = next(entry for entry in candidate["declarations"] if entry["id"] == candidate["target"])
    target["type"] = {"tag": "universe", "level": 0}
    with pytest.raises(_ObligationReplayError, match="environment differs"):
        _replay_first_or_zero(first_or_zero, archive, artifact=json.dumps(candidate).encode(), **native)

    import inspect

    source = Path(inspect.getsourcefile(first_or_zero))
    mutant = tmp_path / source.name
    mutant.write_bytes(source.read_bytes().replace(b"return first(xs)", b"return 0"))
    monkeypatch.setattr(inspect, "getsourcefile", lambda _: str(mutant))
    with pytest.raises(ValueError, match="source differs"):
        _replay_first_or_zero(first_or_zero, archive, **native)


def test_reversed_strict_order_proves_disequality():
    from logos.expr import Eq, Forall, Implies, Lt, Not, Var
    from logos.proofs import prove_condition

    left, right = Var("left", int), Var("right", int)
    goal = Forall(left, Forall(right, Implies(Lt(left, right), Not(Eq(right, left)))))
    assert prove_condition(goal) is not None
