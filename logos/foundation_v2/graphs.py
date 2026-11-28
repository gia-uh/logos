"""Exact finite-domain translation inputs generated from the original models.

The legacy syntax below is an interchange input for elaboration. These
functions neither invoke the legacy checker nor issue verification receipts.
"""
from __future__ import annotations

from collections.abc import Iterable

from logos.domains.graphs import DirectedGraph, Reachability
from logos.domains.temporal import Formula, TemporalModel, Trace
from logos.domains.transition_systems import FiniteTransitionSystem, State
from logos.portable import artifact_bytes


def graph_claim(graph: DirectedGraph, answer: Reachability) -> bytes:
    """Encode a path or separator, with the exact model stamp in the target."""
    statement, proof = graph._certificate(answer)
    return artifact_bytes("finite_graph", statement, (), proof)


def safety_claim(system: FiniteTransitionSystem, invariant: Iterable[State]) -> bytes:
    """Encode initiation, named transition closure and invariant safety."""
    statement, proof = system._certificate(invariant, prove=True)
    return artifact_bytes("finite_safety", statement, (), proof)


def temporal_claim(
    model: TemporalModel,
    formula: Formula,
    bound: int,
    *,
    trace: Trace | None = None,
    expect: bool = True,
    timeout: float | None = None,
) -> bytes:
    """Encode the formula at every bounded prefix, or on one exact trace."""
    statement, proof = model._certificate(formula, bound, trace, expect, timeout, prove=True)
    return artifact_bytes("finite_temporal", statement, (), proof)
