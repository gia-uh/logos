from hashlib import sha256

import pytest

from book.examples.graph_reachability import example_graph, goal_answer, island_answer
from examples.request_ack import claim, complete, failure, protocol
from examples.two_client_lock import INVARIANT, START, VIOLATION, lock_model
from logos.domains.temporal import TemporalCounterexample
from logos.foundation_v2.graphs import graph_claim, safety_claim, temporal_claim


def test_frozen_source_claims_reproduce_exact_inputs():
    graph = example_graph()
    claims = [
        graph_claim(graph, goal_answer(graph)),
        graph_claim(graph, island_answer(graph)),
        safety_claim(lock_model(), INVARIANT),
        temporal_claim(protocol(), claim, 2),
        temporal_claim(protocol(), claim, 2, trace=complete),
        temporal_claim(protocol(missing_ack=True), claim, 2, trace=failure, expect=False),
    ]
    assert [sha256(data).hexdigest() for data in claims] == [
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
    assert graph_claim(graph, island_answer(graph)) != graph_claim(mutant, island_answer(mutant))
    with pytest.raises(ValueError, match="illegal step 2"):
        lock_model().replay_violation(START, VIOLATION)
    lock_model(occupied_acquire=True).replay_violation(START, VIOLATION)
    with pytest.raises(TemporalCounterexample) as rejected:
        temporal_claim(protocol(missing_ack=True), claim, 2)
    assert rejected.value.trace == failure
