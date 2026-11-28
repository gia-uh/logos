"""The reviewed path target and its bridge to checked signed induction."""
from __future__ import annotations

from .graphs_candidates import _path_membership_target
from .programs_translation import _source_language_translator


def _elaborate_path_target():
    """Compute the core type independently of the archived proof."""
    from .translate import Scope

    translator, prelude = _source_language_translator()
    target, _ = translator.formula(_path_membership_target(), Scope())
    return target, [*prelude(), *translator.declarations.values()]


def _zero_bound_induction(translator, node, scope):
    """Adapt a legacy zero-bound induction proof using checked order maps."""
    from . import arithmetic, wire
    from .translate import Proof, TranslationError

    if node["bound"] != {"tag": "int", "value": "0"}:
        raise TranslationError("path induction requires the original zero bound")
    integer = wire.global_("Int")
    zero = arithmetic._int_literal(0)
    index_scope = scope.value(integer, 0)
    predicate, level = translator.formula(node["predicate"], index_scope)
    if level != 0:
        raise TranslationError("signed path induction requires a small predicate")
    motive = wire.lam(integer, predicate)
    base = translator.proof(node["base"], scope)
    step = translator.proof(node["step"], scope)

    nonnegative = wire.app(wire.global_("Int.le"), zero, wire.var(0))
    converted_step = wire.lam(integer, wire.lam(nonnegative, wire.app(
        wire.lift(step.term, 2), wire.var(1),
        wire.app(wire.global_("zero_le_not_lt"), wire.var(1), wire.var(0)),
    )))
    induction = wire.app(wire.global_("Int.inductFromZero"), motive, base.term, converted_step)
    legacy_nonnegative = translator._arrow(
        wire.app(wire.global_("Int.lt"), wire.var(0), zero), 0,
    )
    result = wire.lam(integer, wire.lam(legacy_nonnegative, wire.app(
        wire.lift(induction, 2), wire.var(1),
        wire.app(wire.global_("not_lt_zero_le"), wire.var(1), wire.var(0)),
    )))
    return Proof(result, wire.pi(
        integer, translator._arrow(legacy_nonnegative, 0, predicate, 0),
    ), 0)


def _elaborate_path_membership(
    archived: bytes,
    *,
    order_declarations,
    predecessor_lt: str,
):
    """Replay the pinned path proof using the checked order declarations."""
    import json

    from . import arithmetic, arithmetic_induction, arithmetic_order_dual, wire
    from .receipts import _ObligationEvidence
    from .translate import Proof, TranslationError

    bundle = json.loads(archived)
    expected_type, _ = _elaborate_path_target()
    if bundle["target"] != _path_membership_target():
        raise TranslationError("universal path target differs from the reviewed source")

    translator, prelude = _source_language_translator()
    zero, one = arithmetic._int_literal(0), arithmetic._int_literal(1)
    order_globals = {symbol: wire.global_(symbol) for symbol in ("Int.le", "Int.lt", "Int.add")}

    def relation(symbol, left, right):
        return wire.app(order_globals[symbol], left, right)

    def law(translator, node, scope):
        if node["id"] != "not_lt_le" or len(node["args"]) != 2:
            raise TranslationError(f"unsupported path order law {node['id']!r}")
        left, right = [translator.term(arg, scope).term for arg in node["args"]]
        if right != zero:
            raise TranslationError("path order map requires the exact zero boundary")
        premise = translator._arrow(relation("Int.lt", left, right), 0)
        conclusion = relation("Int.le", right, left)
        return Proof(wire.app(wire.global_("not_lt_zero_le"), left),
                     translator._arrow(premise, 0, conclusion, 0), 0)

    def linear(translator, node, scope):
        if len(node["terms"]) != 1 or node["terms"][0]["coefficient"] != "1":
            raise TranslationError("unsupported linear path certificate")
        binder = node["terms"][0]["binder"]
        binding = next((entry for name, entry in reversed(scope.hypotheses) if name == binder), None)
        if binding is None:
            raise TranslationError(f"unbound linear premise {binder!r}")
        premise = scope.reference(binding)
        goal, level = translator.formula(node["conclusion"], scope)
        goal_node = node["conclusion"]
        if goal_node["tag"] == "lt":
            lhs = translator.term(goal_node["left"], scope).term
            rhs = translator.term(goal_node["right"], scope).term
            if premise.type == relation("Int.lt", relation("Int.add", lhs, one), rhs):
                return Proof(wire.app(wire.global_(predecessor_lt), lhs, rhs, premise.term),
                             goal, level)
        elif goal_node["tag"] == "le":
            right = goal_node["right"]
            if right["tag"] == "add":
                index = translator.term(right["left"], scope).term
                if (
                    goal == relation("Int.le", zero, relation("Int.add", index, one))
                    and premise.type == relation("Int.le", zero, index)
                ):
                    return Proof(wire.app(wire.global_("zero_le_add_one"), index, premise.term),
                                 goal, level)
        raise TranslationError("linear step does not match a checked path inference")

    translator.proof_handlers.update({"induction": _zero_bound_induction, "core_law": law, "linear": linear})
    translator.logic.eliminate(translator.logic.equality(0), 0)
    translator.logic.eliminate(translator.logic.false(), 0)
    output = json.loads(translator.translate(bundle))
    target = next(entry for entry in output["declarations"] if entry["id"] == output["target"])
    if target["type"] != expected_type:
        raise TranslationError("elaborated path theorem differs from the reviewed source")
    logic = [entry for entry in output["declarations"] if entry["id"].startswith("logic.")]
    proofs = [entry for entry in output["declarations"] if not entry["id"].startswith("logic.")]
    math = prelude(
        "Int.inductFromZero", "not_lt_zero_le", "zero_le_not_lt",
        "zero_le_add_one", predecessor_lt,
        additional_declarations=[
            *arithmetic_induction._signed_induction_declarations(),
            *arithmetic_order_dual._zero_order_declarations(),
            *order_declarations,
        ],
    )
    artifact = wire.encode([*logic, *math, *proofs], target["id"])
    return _ObligationEvidence(artifact, target["id"], expected_type)
