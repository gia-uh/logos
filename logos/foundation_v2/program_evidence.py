"""Compact the conjunction projections that dominate source VC evidence."""
from functools import cache

from . import wire as w
from .legacy_math import _law, _legacy_translator, _linear, _operation, _registry, require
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


def _program_translator():
    translator = _legacy_translator(
        math_registry=_program_registry,
        term_handlers={"add": _add},
        recursor_handler=_bind_recursor,
        proof_handlers={"recursor_base": _equation, "recursor_step": _equation,
                        "linear": _linear_evidence, "core_law": _core_law},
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
