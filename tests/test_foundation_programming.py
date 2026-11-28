import json
import os
from pathlib import Path

import pytest

from book.examples.binary_search import binary_search
from book.examples.declarative_calls import first_or_zero
from logos import function
from logos.expr import ForallNode, Implies
from logos.foundation_v2.programs import source_obligations
from logos.foundation_v2.receipts import (
    ObligationEvidence, ObligationReplayError, check_obligation,
)


@function
def constant() -> int:
    return 7


def test_regenerate_program_conditions_and_callees():
    search, = source_obligations(binary_search)
    assert tuple(search.conditions) == (
        "loop0.preserve.below_cut", "loop0.preserve.above_cut",
        "loop0.preserve.keeps_order", "loop0.preserve.bounds",
        "loop0.preserve.answer_or_searching", "loop0.exit",
        "loop0.variant_nonnegative.remaining",
        "loop0.variant_decreases.remaining", "read0", "read1", "main",
    )
    callee, caller = source_obligations(first_or_zero)
    assert callee.name == "first"
    assert tuple(callee.conditions) == ("read0", "main")
    assert tuple(caller.conditions) == ("call0.requires.nonempty", "main")
    assert callee.source_ref != caller.source_ref
    assert source_obligations(first_or_zero)[1].source_ref == caller.source_ref


def test_trivial_postcondition_is_still_an_implication():
    plan, = source_obligations(constant)
    assert isinstance(plan.contract, ForallNode)
    assert isinstance(plan.contract.body, Implies)


def test_strict_foundation_replay_checks_target_type_and_source(tmp_path):
    checker = os.environ.get("LOGOS_FOUNDATION_CHECKER")
    if checker is None:
        pytest.skip("set LOGOS_FOUNDATION_CHECKER to the installed foundation checker")
    fixture = Path(__file__).resolve().parents[1] / "checker/tests/fixtures/foundation/dependent-identity.json"
    artifact = json.loads(fixture.read_bytes())
    expected_type = artifact["declarations"][-1]["type"]
    artifact["program_ref"] = "python:example:source-digest"

    def replay(value, expected=expected_type, source_ref=artifact["program_ref"]):
        return check_obligation(
            "main", ObligationEvidence(json.dumps(value).encode(), "identity", expected),
            checker=Path(checker), cwd=tmp_path, source_ref=source_ref,
        )

    assert json.loads(replay(artifact).judgment_json)["assumptions"] == []
    with pytest.raises(ObligationReplayError, match="differs"):
        replay(artifact, source_ref="python:mutant:different-source")
    with pytest.raises(ObligationReplayError, match="differs"):
        replay(artifact, expected={"tag": "universe", "level": 0})
    artifact["declarations"][-1]["body"] = {"tag": "var", "index": 99}
    with pytest.raises(ObligationReplayError, match="exited 1"):
        replay(artifact)
