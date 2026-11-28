from hashlib import sha256
import json
import os
from pathlib import Path

import pytest

from book.examples.graph_reachability import example_graph, goal_answer, island_answer
from examples.request_ack import claim, complete, failure, protocol
from examples.two_client_lock import INVARIANT, START, VIOLATION, lock_model
from logos.domains.temporal import TemporalCounterexample
from logos.foundation_v2.graphs import (
    _elaborate_finite_claim, _graph_claim, _safety_claim, _temporal_claim,
)
from logos.foundation_v2.receipts import _ObligationReplayError, _check_regenerated_claim


def _source_claims():
    graph = example_graph()
    return [
        _graph_claim(graph, goal_answer(graph)),
        _graph_claim(graph, island_answer(graph)),
        _safety_claim(lock_model(), INVARIANT),
        _temporal_claim(protocol(), claim, 2),
        _temporal_claim(protocol(), claim, 2, trace=complete),
        _temporal_claim(protocol(missing_ack=True), claim, 2, trace=failure, expect=False),
    ]



def test_frozen_source_claims_reproduce_exact_inputs():
    assert [sha256(data).hexdigest() for data in _source_claims()] == [
        "1f3be31a099211d04f89f6c9a76a67b974466b196991748a78cdaa7b61edadba",
        "fbbec9a927594ccadb155668ebc6dd2ce7601d80310f77e2a46a36b19111514d",
        "15383b17bac6128864ec8a3e0635f1f04e985db84f1e47e365a3902c9fa13df6",
        "36ee1e61bc4b04f15e10483578eb631bb7e3231afb47d21ae2e93a11dfacca5a",
        "fb44a5422d2d8ee861887b966fe0e5aeaeb93fa408a8161b2682c9251b33118b",
        "ec545ae8185ccea8c297bef04cafae157c854fe799b2e044712d082d43515766",
    ]


def test_mutated_domain_inputs_preserve_distinct_claims_and_failures():
    graph = example_graph()
    mutant = example_graph(route_to_island=True)
    assert _graph_claim(graph, island_answer(graph)) != _graph_claim(mutant, island_answer(mutant))
    with pytest.raises(ValueError, match="illegal step 2"):
        lock_model().replay_violation(START, VIOLATION)
    lock_model(occupied_acquire=True).replay_violation(START, VIOLATION)
    with pytest.raises(TemporalCounterexample) as rejected:
        _temporal_claim(protocol(missing_ack=True), claim, 2)
    assert rejected.value.trace == failure


def test_foundation_replays_exact_source_claims_and_rejects_changed_stamp(tmp_path):
    checker = os.environ.get("LOGOS_FOUNDATION_CHECKER")
    if checker is None:
        pytest.skip("set LOGOS_FOUNDATION_CHECKER to the installed foundation checker")
    pytest.importorskip("logos.foundation_v2.translate")
    pytest.importorskip("logos.foundation_v2.arithmetic_compact")
    options = {"checker": Path(checker), "cwd": tmp_path}

    regenerated_claims = _source_claims()
    independent_claims = _source_claims()
    for original, independent in zip(regenerated_claims, independent_claims, strict=True):
        expected = _elaborate_finite_claim(original)
        supplied = _elaborate_finite_claim(independent)
        result = _check_regenerated_claim(expected, supplied, **options)
        assert json.loads(result.judgment_json)["assumptions"] == []

    original = regenerated_claims[0]
    bundle = json.loads(original)
    stamp = bundle["target"]
    while stamp["tag"] == "and":
        stamp = stamp["left"]
    value = stamp["left"]["value"]
    assert int(value).bit_length() >= 250
    changed_value = str(int(value) ^ 1)
    # This changes the target and all copies of the stamp in the proof.
    mutated = json.dumps(bundle).replace(f'"{value}"', f'"{changed_value}"').encode()
    candidate = _elaborate_finite_claim(mutated)
    _check_regenerated_claim(candidate, candidate, **options)
    with pytest.raises(_ObligationReplayError, match="differs from regenerated source"):
        _check_regenerated_claim(_elaborate_finite_claim(original), candidate, **options)
