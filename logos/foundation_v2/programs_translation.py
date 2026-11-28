"""Elaborate supported source obligations with the shared foundation libraries."""
from __future__ import annotations

from hashlib import sha256
import inspect
import json

from logos.contracts import ContractTheorem
from logos.expr import Expr
from logos.kernel import ProofTerm
from logos.portable import artifact_bytes, statement_declarations
from logos.proofs import prove_condition

from .programs import _source_reference
from .receipts import _ObligationEvidence


def _program_obligation_input(name: str, goal: Expr, proof: ProofTerm | None = None) -> bytes:
    """Serialize a candidate proof of an exact VC without checking it."""
    if proof is None:
        proof = prove_condition(goal)
    return artifact_bytes(name, goal, (), proof)


def _elaborate_program_obligation(name: str, goal: Expr, source_ref: str) -> _ObligationEvidence:
    """Generate and elaborate a candidate proof, failing on unsupported rules."""
    return _elaborate_program_input(_program_obligation_input(name, goal), source_ref)


def _elaborate_source_contract(theorem: ContractTheorem) -> tuple[str, _ObligationEvidence]:
    """Translate an existing direct source contract with its precise target."""
    theorem._revalidate()
    target = theorem.statement
    proof = theorem._run_proof(target)
    artifact = artifact_bytes(theorem.name, target, statement_declarations(target), proof)
    # Bind the whole function, including the unselected branch.
    source = inspect.getsource(theorem.about).encode()
    digest = sha256(source + b"\0" + artifact).hexdigest()
    source_ref = _source_reference(theorem.about, theorem.name, digest)
    return source_ref, _elaborate_program_input(artifact, source_ref)


def _source_language_translator():
    from . import arithmetic, arithmetic_order, sequence, wire
    from .translate import LegacyTranslator, Proof, TranslationError, TypedTerm

    roots = set()
    functions = {}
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

    def bind_functions(translator, entries, scope):
        for entry in entries:
            result, level = translator.sort(entry["result"], scope)
            domains = [translator.sort(tag, scope)[0] for tag in entry["params"]]
            function_type = translator._close(result, domains, wire.pi)
            id_ = entry["id"]
            if "body" in entry:
                local = scope
                for domain in domains:
                    local = local.value(domain, 0)
                body = translator.term(entry["body"], local)
                function = translator.add(wire.definition(
                    f"source.function.{id_}", function_type,
                    translator._close(body.term, domains, wire.lam),
                ))
            else:
                # Old opaque call symbols range over functions. An explicit
                # binder preserves that scope without a global postulate.
                function = None
                translator._domains.append(function_type)
                translator._scope = translator._scope.value(function_type, 0, symbol=id_)
            functions[id_] = function, result, level

    def call(translator, node, scope):
        function, result, level = functions[node["id"]]
        if function is None:
            entry = next(value for id_, value in scope.symbols if id_ == node["id"])
            function = scope.reference(entry).term
        arguments = [translator.term(arg, scope).term for arg in node["args"]]
        return TypedTerm(wire.app(function, *arguments), result, level)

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
            "app": call,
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
        bundle_handlers={"functions": bind_functions},
    )
    def prelude(*additional_roots, additional_declarations=()):
        registry = (
            arithmetic._arithmetic_declarations()
            + arithmetic_order._order_declarations()
            + sequence._sequence_declarations()
            + list(additional_declarations)
        )
        return arithmetic._required_declarations(registry, roots.union(additional_roots))

    return translator, prelude


def _elaborate_program_input(artifact: bytes, source_ref: str) -> _ObligationEvidence:
    from . import wire

    translator, prelude = _source_language_translator()
    output = json.loads(translator.translate(json.loads(artifact), program_ref=source_ref))
    declarations = [*prelude(), *output["declarations"]]
    selected = next(entry for entry in declarations if entry["id"] == output["target"])
    artifact = wire.encode(declarations, output["target"], program_ref=source_ref)
    return _ObligationEvidence(artifact, output["target"], selected["type"])
