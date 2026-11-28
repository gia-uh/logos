"""Translate legacy arithmetic and sequence evidence through the checked prelude."""
from functools import cache
import json
import re

from . import wire as w
from .legacy_functions import _bind_functions, _call
from .translate import LegacyTranslator, Proof, TranslationError, TypedTerm


_OPERATIONS = {
    **{tag: (f"Int.{tag}", "int", ("left", "right")) for tag in ("add", "sub", "mul", "div")},
    **{tag: (f"Int.{tag}", "prop", ("left", "right")) for tag in ("le", "lt")},
    "neg": ("Int.neg", "int", ("operand",)),
    "len": ("Seq.len", "int", ("seq",)),
    "nth": ("Seq.nth", "int", ("seq", "index")),
    "sorted": ("Seq.sorted", "prop", ("seq",)),
}


@cache
def _registry():
    from .arithmetic import _arithmetic_declarations
    from .arithmetic_equality import _equality_declarations
    from .arithmetic_order import _logic_order_declarations, _order_declarations
    from .arithmetic_order_dual import _zero_order_declarations
    from .arithmetic_induction import _signed_induction_declarations
    from .sequence import _sequence_declarations, _sequence_equality_declarations

    return (
        _arithmetic_declarations() + _order_declarations() + _sequence_declarations()
        + _logic_order_declarations() + _equality_declarations() + _sequence_equality_declarations()
        + _zero_order_declarations() + _signed_induction_declarations()
    )


def require(translator, name):
    try:
        from .arithmetic import _required_declarations
        declarations = _required_declarations(_registry(), (name,))
    except ModuleNotFoundError as error:
        if error.name != f"{__package__}.arithmetic":
            raise
        raise TranslationError(f"native arithmetic provider required for {name!r}") from error
    members = {declaration["id"] for declaration in declarations}
    for declaration in declarations:
        members.update(member["id"] for member in declaration.get("constructors", ()))
        members.update(member["id"] for member in declaration.get("eliminators", ()))
    if name not in members:
        raise TranslationError(f"no checked native declaration for {name!r}")
    for declaration in declarations:
        translator.add(declaration)
    return w.global_(name)


def _sort(translator, name, _scope):
    return require(translator, {"int": "Int", "seq": "Seq"}[name]), 0


def _literal(translator, node, scope):
    domain, level = translator.sort("int", scope)
    from .arithmetic import _int_literal

    return TypedTerm(_int_literal(int(node["value"])), domain, level)


def _operation(translator, node, scope):
    name, result, keys = _OPERATIONS[node["tag"]]
    domain, level = translator.sort(result, scope)
    args = [translator.term(node[key], scope).term for key in keys]
    return TypedTerm(w.app(require(translator, name), *args), domain, level)


def _sequence(translator, node, scope):
    name = {"empty": "nil", "singleton": "singleton", "concat": "concat", "slice": "slice"}.get(node["op"])
    if name is None:
        raise TranslationError(f"unsupported legacy term value/{node['op']}")
    args = [translator.term(arg, scope).term for arg in node["args"]]
    domain, level = translator.sort("seq", scope)
    return TypedTerm(w.app(require(translator, f"Seq.{name}"), *args), domain, level)


@cache
def _law_schema(name):
    from logos.core_laws import LAWS
    from logos.expr import Lit, Var
    from logos.kernel import Refl
    from logos.portable import artifact_bytes
    from logos.sequence import Seq

    if name not in LAWS:
        raise TranslationError(f"unsupported legacy evidence core_law/{name}")
    sorts, schema = LAWS[name]
    formals = tuple(Var(f"argument{i}", {"int": int, "seq": Seq}[sort])
                    for i, sort in enumerate(sorts))
    encoded = json.loads(artifact_bytes("schema", schema(*formals), formals, Refl(Lit(0))))
    return encoded["target"], encoded["declarations"]


def _law(translator, node, scope):
    name = node["id"]
    syntax, formals = _law_schema(name)
    arguments = [translator.term(argument, scope).term for argument in node["args"]]
    if len(arguments) != len(formals):
        raise TranslationError(f"wrong argument count for legacy law {name!r}")
    local = scope
    for formal in formals:
        domain, level = translator.sort(formal["sort"], local)
        local = local.value(domain, level, symbol=formal["id"])
    claim, level = translator.formula(syntax, local)
    for index in range(len(arguments) - 1, -1, -1):
        claim = w.instantiate(claim, w.lift(arguments[index], index))
    translator.logic.eliminate(translator.logic.equality(0), 0)
    translator.logic.eliminate(translator.logic.false(), 0)
    provider_name = name
    if name == "not_lt_le" and _is_zero(node["args"][1]):
        provider_name = "not_lt_zero_le"
        arguments = arguments[:1]
    head = require(translator, provider_name)
    if translator.declarations[provider_name]["kind"] != "theorem":
        raise TranslationError(f"no checked native theorem for legacy law {name!r}")
    return Proof(w.app(head, *arguments), claim, level)


def _is_zero(node):
    return node["tag"] == "int" and int(node["value"]) == 0


def _signed_induction(translator, node, scope):
    if not _is_zero(node["bound"]):
        raise TranslationError("no checked native signed induction for this lower bound")
    integer, _ = translator.sort("int", scope)
    zero = translator.term(node["bound"], scope).term
    predicate, level = translator.formula(node["predicate"], scope.value(integer, 0))
    if level != 0:
        raise TranslationError("checked native signed induction requires a level-zero predicate")
    base = translator.proof(node["base"], scope)
    step = translator.proof(node["step"], scope)
    if step.type["tag"] != "pi" or step.type["domain"] != integer:
        raise TranslationError("signed induction step must universally quantify an integer")
    translator.logic.eliminate(translator.logic.equality(0), 0)
    translator.logic.eliminate(translator.logic.false(), 0)
    induction = require(translator, "Int.inductFromZero")
    to_le = require(translator, "not_lt_zero_le")
    to_not_lt = require(translator, "zero_le_not_lt")
    le = w.app(require(translator, "Int.le"), zero, w.var(0))
    lt = w.app(require(translator, "Int.lt"), w.var(0), zero)
    not_lt = translator._arrow(lt, 0)
    step_at_i = w.app(w.lift(step.term, 2), w.var(1), w.app(to_not_lt, w.var(1), w.var(0)))
    adapted_step = w.lam(integer, w.lam(le, step_at_i))
    checked = w.app(induction, w.lam(integer, predicate), base.term, adapted_step)
    conclusion = w.app(w.lift(checked, 2), w.var(1), w.app(to_le, w.var(1), w.var(0)))
    return Proof(w.lam(integer, w.lam(not_lt, conclusion)),
                 w.pi(integer, translator._arrow(not_lt, 0, predicate, 0)), 0)


def _linear(translator, node, scope):
    goal = node["conclusion"]
    coefficients = node["terms"]
    if len(coefficients) != 1:
        raise TranslationError("no checked native linear combination for these coefficients")
    coefficient = coefficients[0]["coefficient"]
    if not re.fullmatch(r"[+-]?[0-9]+(?:/[+-]?[0-9]+)?", coefficient):
        raise TranslationError("invalid legacy linear coefficient")
    numerator, _, denominator = coefficient.partition("/")
    if int(numerator) == 0 or int(numerator) != int(denominator or "1"):
        raise TranslationError("no checked native linear combination for this coefficient")
    if goal["tag"] == "le" and _is_zero(goal["left"]) and goal["right"]["tag"] == "add":
        successor = goal["right"]
        one = successor["right"]
        if one["tag"] == "int" and int(one["value"]) == 1:
            arg = successor["left"]
            premise = translator.proof({"tag": "hyp_ref", "binder": coefficients[0]["binder"]}, scope)
            expected, _ = translator.formula({"tag": "le", "left": goal["left"], "right": arg}, scope)
            if premise.type != expected:
                raise TranslationError("linear successor requires the referenced nonnegative premise")
            claim, level = translator.formula(goal, scope)
            lemma = require(translator, "zero_le_add_one")
            return Proof(w.app(lemma, translator.term(arg, scope).term, premise.term), claim, level)
    raise TranslationError("no checked native linear combination for this judgment")


def _legacy_translator(*, term_handlers=None, proof_handlers=None, bundle_handlers=None, **options):
    """Build a translator with the checked arithmetic and sequence handlers."""
    return LegacyTranslator(
        sort_handlers={"int": _sort, "seq": _sort},
        term_handlers={"int": _literal, "value": _sequence, "app": _call,
                       **dict.fromkeys(_OPERATIONS, _operation),
                       **(term_handlers or {})},
        proof_handlers={"core_law": _law, "induction": _signed_induction, "linear": _linear,
                        **(proof_handlers or {})},
        bundle_handlers={"functions": _bind_functions, **(bundle_handlers or {})},
        abstract_globals=("Int.lt",),
        **options,
    )
