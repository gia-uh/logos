"""Elaborate supported source obligations with the shared foundation libraries."""
from __future__ import annotations

import json

from logos.expr import Expr
from logos.kernel import ProofTerm
from logos.portable import artifact_bytes
from logos.proofs import prove_condition

from .receipts import _ObligationEvidence


def _program_obligation_input(name: str, goal: Expr, proof: ProofTerm | None = None) -> bytes:
    """Serialize a candidate proof of an exact VC without checking it."""
    if proof is None:
        proof = prove_condition(goal)
    return artifact_bytes(name, goal, (), proof)


def _elaborate_program_obligation(name: str, goal: Expr, source_ref: str) -> _ObligationEvidence:
    """Generate and elaborate a candidate proof, failing on unsupported rules."""
    from . import arithmetic, arithmetic_order, sequence, wire
    from .translate import LegacyTranslator, Proof, TranslationError, TypedTerm

    roots = set()
    integer = wire.global_("Int")
    seq = wire.global_("Seq")
    small = wire.universe(0)

    def symbol(id_):
        roots.add(id_)
        return wire.global_(id_)

    def sort(_, tag, __):
        return symbol({"int": "Int", "seq": "Seq"}[tag]), 0

    def literal(_, node, __):
        symbol("Int")
        return TypedTerm(arithmetic._int_literal(int(node["value"])), integer, 0)

    def operator(id_, result, level, *keys):
        def visit(translator, node, scope):
            args = [translator.term(node[key], scope).term for key in keys]
            return TypedTerm(wire.app(symbol(id_), *args), result, level)
        return visit

    def law(translator, node, scope):
        if node["id"] != "le_refl" or len(node["args"]) != 1:
            raise TranslationError(f"unsupported program order law {node['id']!r}")
        value = translator.term(node["args"][0], scope).term
        return Proof(
            wire.app(symbol("le_refl"), value),
            wire.app(symbol("Int.le"), value, value),
            0,
        )

    translator = LegacyTranslator(
        sort_handlers={"int": sort, "seq": sort},
        term_handlers={
            "int": literal,
            "add": operator("Int.add", integer, 0, "left", "right"),
            "sub": operator("Int.sub", integer, 0, "left", "right"),
            "mul": operator("Int.mul", integer, 0, "left", "right"),
            "div": operator("Int.div", integer, 0, "left", "right"),
            "neg": operator("Int.neg", integer, 0, "operand"),
            "le": operator("Int.le", small, 1, "left", "right"),
            "lt": operator("Int.lt", small, 1, "left", "right"),
            "len": operator("Seq.len", integer, 0, "seq"),
            "nth": operator("Seq.nth", integer, 0, "seq", "index"),
            "sorted": operator("Seq.sorted", small, 1, "seq"),
        },
        proof_handlers={"core_law": law},
    )
    output = json.loads(translator.translate(
        json.loads(_program_obligation_input(name, goal)), program_ref=source_ref,
    ))
    registry = (
        arithmetic._arithmetic_declarations()
        + arithmetic_order._order_declarations()
        + sequence._sequence_declarations()
    )
    prelude = arithmetic._required_declarations(registry, roots)
    declarations = [*prelude, *output["declarations"]]
    selected = next(entry for entry in declarations if entry["id"] == output["target"])
    artifact = wire.encode(declarations, output["target"], program_ref=source_ref)
    return _ObligationEvidence(artifact, output["target"], selected["type"])
