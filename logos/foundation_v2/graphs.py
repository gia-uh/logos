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


def _graph_claim(graph: DirectedGraph, answer: Reachability) -> bytes:
    """Encode a path or separator, with the exact model stamp in the target."""
    statement, proof = graph._certificate(answer)
    return artifact_bytes("finite_graph", statement, (), proof)


def _safety_claim(system: FiniteTransitionSystem, invariant: Iterable[State]) -> bytes:
    """Encode initiation, named transition closure and invariant safety."""
    statement, proof = system._certificate(invariant, prove=True)
    return artifact_bytes("finite_safety", statement, (), proof)


def _temporal_claim(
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


def _elaborate_finite_claim(source_claim: bytes) -> bytes:
    """Elaborate a closed instance claim into a foundation certificate."""
    import json

    from . import wire
    from .arithmetic_compact import _compact_declarations, _int_literal
    from .translate import LegacyTranslator, Scope, TypedTerm

    bundle = json.loads(source_claim)
    if (
        bundle["format"] != "logos-proof-v1"
        or bundle["theory"] != "logos-core-v1"
        or bundle["declarations"] or bundle["lemmas"] or bundle["custom_axioms"]
        or bundle["name"] not in {"finite_graph", "finite_safety", "finite_temporal"}
    ):
        raise ValueError("expected a closed finite-domain claim")

    def integer(translator, node, scope):
        return TypedTerm(_int_literal(int(node["value"])), wire.global_("Int"), 0)

    translator = LegacyTranslator(term_handlers={"int": integer})
    for declaration in _compact_declarations():
        translator.add(declaration)
    scope = Scope()
    target_type, _ = translator.formula(bundle["target"], scope)
    proof = translator.proof(bundle["proof"], scope)
    target = bundle["name"]
    translator.add(wire.theorem(target, target_type, proof.term))
    return wire.encode(list(translator.declarations.values()), target)
