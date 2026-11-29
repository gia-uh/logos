"""Compact the conjunction projections that dominate source VC evidence."""
from dataclasses import dataclass
from functools import cache
import json

from . import wire as w
from .legacy_math import (
    _law, _legacy_translator, _linear, _linear_addition, _operation, _registry,
    require,
)
from .logic import Logic
from .program_recursion import _recursion_declarations
from .program_recursion_translation import _bind_recursor, _equation
from .program_zero_order import _zero_comparison_declarations
from .translate import Proof, TypedTerm, _spine


class _ProgramLogic(Logic):
    def _eliminate(self, family, level, *arguments):
        if family["id"].startswith("logic.And.") and len(arguments) == 5:
            a, b, motive, method, proof = arguments
            for index, conclusion in enumerate((a, b)):
                if (motive == w.lam(w.app(family, a, b), w.lift(conclusion))
                        and method == w.lam(a, w.lam(w.lift(b), w.var(1 - index)))):
                    return w.app(self._projection(family, level, index), a, b, proof)
        return super().eliminate(family, level, *arguments)

    eliminate = _eliminate

    def _projection(self, family, level, index):
        left, right = map(int, family["id"].split(".")[-2:])
        name = f'{family["id"]}.project.{index}'
        result = w.var(2 - index)
        pair = w.app(family, w.var(1), w.var(0))
        motive = w.lam(w.lift(pair), w.lift(result))
        method = w.lam(w.var(2), w.lam(w.var(2), w.var(1 - index)))
        body = super().eliminate(family, level, w.var(2), w.var(1), motive, method, w.var(0))
        type_ = result
        for domain in (pair, w.universe(right), w.universe(left)):
            type_ = w.pi(domain, type_)
            body = w.lam(domain, body)
        return self._add(w.theorem(name, type_, body))


def _used_evidence(proof):
    """Keep only local facts whose binder occurs in the retained evidence."""
    def visit(value):
        if isinstance(value, list):
            results = [visit(item) for item in value]
            return [item for item, _ in results], set().union(*(used for _, used in results))
        if not isinstance(value, dict):
            return value, set()
        if value.get("tag") == "have":
            body, used = visit(value["body"])
            if value["binder"] not in used:
                return body, used
            result = {key: visit(item) for key, item in value.items() if key != "body"}
            result["body"] = body, used
        else:
            result = {key: visit(item) for key, item in value.items()}
        names = set().union(*(used for _, used in result.values()))
        if "binder" in value:
            names.add(value["binder"])
        return {key: item for key, (item, _) in result.items()}, names

    return visit(proof)[0]


@cache
def _program_registry():
    return _registry() + _recursion_declarations() + _zero_comparison_declarations()


@dataclass(frozen=True)
class _TotalDivisionReplay:
    """The one archived strict step the total division sign law may replace.

    Constructed only by the pinned ``adapt`` replay, after the frozen archive
    and its live source have been checked and after the exact step has been
    found once in both the packaged proof and the archive.  ``node`` is the
    canonical JSON of that ``div_nonneg`` application, ``sorts`` its enclosing
    universal binder sorts and ``hypotheses`` its enclosing proof binders.
    """

    node: str
    sorts: tuple[str, ...]
    hypotheses: tuple[str, ...]


def _canonical_node(node):
    return json.dumps(node, sort_keys=True, separators=(",", ":"))


def _program_translator(*, total_division=None):
    """The shared program elaborator.

    The total-division rewrite is off unless ``total_division`` names the one
    exact archived step.  The generic and public entry points therefore keep
    the conservative ``div_nonneg`` check and never accept a guessed strict
    premise.
    """
    pre_handlers = {}
    if total_division is not None:
        def handler(translator, node, scope, policy=total_division):
            return _div_nonneg_total_elim(translator, node, scope, policy)

        pre_handlers["implies_elim"] = handler
    translator = _legacy_translator(
        math_registry=_program_registry,
        term_handlers={"add": _add},
        recursor_handler=_bind_recursor,
        proof_handlers={"recursor_base": _equation, "recursor_step": _equation,
                        "linear": _linear_evidence, "core_law": _core_law},
        pre_handlers=pre_handlers,
    )
    translator.logic = _ProgramLogic(translator.add)
    return translator


def _add(translator, node, scope):
    if node["right"] == {"tag": "int", "value": "1"}:
        left = translator.term(node["left"], scope)
        return TypedTerm(w.app(require(translator, "Int.succ"), left.term), left.type, left.level)
    return _operation(translator, node, scope)


def _core_law(translator, node, scope):
    name = node["id"]
    args = node["args"]
    zero = {"tag": "int", "value": "0"}
    if (name not in {"lt_to_le", "le_antisymm", "lt_trichotomy"} or len(args) != 2
            or zero not in args or (name == "lt_trichotomy" and args[0] != zero)):
        return _law(translator, node, scope)
    left, right = args
    reverse = int(left != zero)

    def relation(tag, left, right):
        return {"tag": tag, "left": left, "right": right}

    a_le_b = relation("le", left, right)
    a_lt_b = relation("lt", left, right)
    equal = relation("eq", left, right)
    if name == "lt_to_le":
        provider = f"program.zero.ltToLe.{reverse}"
        syntax = relation("implies", a_lt_b, a_le_b)
    elif name == "le_antisymm":
        provider = f"program.zero.leAntisymm.{reverse}"
        syntax = relation("implies", a_le_b, relation("implies", relation("le", right, left), equal))
    else:
        provider = "program.zero.ltTrichotomy"
        syntax = relation("or", a_lt_b, relation("or", equal, relation("lt", right, left)))
    claim, level = translator.formula(syntax, scope)
    value = translator.term(args[1 - reverse], scope).term
    return Proof(w.app(require(translator, provider), value), claim, level)


def _zero_literal(node):
    return isinstance(node, dict) and node.get("tag") == "int" and node.get("value") == "0"


def _div_nonneg_total_elim(translator, node, scope, policy):
    """Rederive ``0 <= x / y`` for the exact archived strict step.

    The archived exit evidence proves ``0 < y`` for a denominator ``y`` that is
    a non-negative base plus a positive ground literal, which costs a large
    positive-addition provider.  Both the sign of the quotient and the exact
    original judgment only need ``0 <= y``: the compact wire division is total
    and maps a zero denominator to zero, and the replaced strict step is
    checked separately as its own strict certificate.  The rewrite therefore
    applies only when the node and its binder context equal that one archived
    step; never to an arbitrary proof of the same shape.
    """

    if _canonical_node(node) != policy.node:
        return None
    if (len(scope.bound) != len(policy.sorts)
            or tuple(entry[1] for entry in scope.bound)
            != tuple(translator.sort(sort, scope)[0] for sort in policy.sorts)
            or tuple(name for name, _ in scope.hypotheses) != policy.hypotheses):
        return None

    implication = node.get("implication")
    if not (isinstance(implication, dict) and implication.get("tag") == "implies_elim"):
        return None
    law = implication.get("implication")
    if not (isinstance(law, dict) and law.get("tag") == "core_law"
            and law.get("id") == "div_nonneg"):
        return None
    arguments = law.get("args")
    if not (isinstance(arguments, list) and len(arguments) == 2):
        return None
    premise = node.get("premise")
    if not (isinstance(premise, dict) and premise.get("tag") == "linear"):
        return None
    conclusion = premise.get("conclusion")
    if not (isinstance(conclusion, dict) and conclusion.get("tag") == "lt"
            and _zero_literal(conclusion.get("left"))
            and conclusion.get("right") == arguments[1]):
        return None
    denominator = arguments[1]
    if not isinstance(denominator, dict) or denominator.get("tag") != "add":
        return None
    terms = premise.get("terms")
    if not isinstance(terms, list) or not terms:
        return None
    try:
        numerator = translator.term(arguments[0], scope)
        divisor = translator.term(denominator, scope)
        integer, _ = translator.sort("int", scope)
        if numerator.type != integer or divisor.type != integer:
            return None
        zero = translator.term({"tag": "int", "value": "0"}, scope).term
        le = require(translator, "Int.le")
        numerator_proof = translator.proof(implication["premise"], scope)
        if w.app(le, zero, numerator.term) != numerator_proof.type:
            return None
        synthetic = {"tag": "le", "left": {"tag": "int", "value": "0"},
                     "right": denominator}
        claim, level = translator.formula(synthetic, scope)
        cited = [translator.proof({"tag": "hyp_ref", "binder": term["binder"]}, scope)
                 for term in terms]
        denominator_proof = _linear_addition(
            translator, synthetic, scope, terms, cited, claim, level,
        )
    except (TranslationError, KeyError):
        return None
    if denominator_proof is None or claim != w.app(le, zero, divisor.term):
        return None
    head = require(translator, "div_nonneg_total")
    target = w.app(le, zero, w.app(require(translator, "Int.div"),
                                   numerator.term, divisor.term))
    body = w.app(head, numerator.term, divisor.term,
                 numerator_proof.term, denominator_proof.term)
    return Proof(body, target, 0)


def _linear_evidence(translator, node, scope):
    # The original proof may contain a closed literal comparison inside a
    # universally quantified VC. The kernel checks the actual comparison.
    goal = node["conclusion"]
    if (not node["terms"] and goal["tag"] in {"le", "lt"}
            and goal["left"]["tag"] == goal["right"]["tag"] == "int"):
        proposition, level = translator.formula(goal, scope)
        name = f"program.literal.{len(translator.declarations)}"
        witness = require(translator, "Order.tt")
        # Attach a theorem to the actual comparison so abstraction also
        # carries its evidence as a parameter.
        return Proof(translator.add(w.theorem(name, proposition, witness)), proposition, level)
    terms = node["terms"]
    if goal["tag"] == "false" and len(terms) == 2 and all(term["coefficient"] == "1" for term in terms):
        premises = [translator.proof({"tag": "hyp_ref", "binder": term["binder"]}, scope) for term in terms]
        proof = _zero_contradiction(translator, premises, scope)
        if proof is not None:
            return proof
    return _linear(translator, node, scope)


def _zero_contradiction(translator, premises, scope):
    zero = translator.term({"tag": "int", "value": "0"}, scope).term
    equal, strict = sorted(premises, key=lambda proof: _spine(proof.type)[0].get("id", ""), reverse=True)
    eq_head, eq_args = _spine(equal.type)
    lt_head, lt_args = _spine(strict.type)
    integer = w.global_("Int")
    if eq_head != translator.logic.equality(0) or len(eq_args) != 3 or eq_args[0] != integer:
        return None
    if lt_head != w.global_("Int.lt") or len(lt_args) != 2:
        return None
    _, left, right = eq_args
    if right != zero or lt_args not in ((zero, left), (left, zero)):
        return None
    predicate = w.app(lt_head, w.lift(zero), w.var(0)) if lt_args[0] == zero else w.app(
        lt_head, w.var(0), w.lift(zero),
    )
    impossible = translator.logic.transport(integer, 0, left, right, equal.term, predicate, strict.term, 0)
    translator.logic.eliminate(translator.logic.false(), 0)
    return Proof(w.app(require(translator, "program.zero.ltIrrefl"), impossible), translator.logic.false(), 0)
