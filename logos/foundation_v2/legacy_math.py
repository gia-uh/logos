"""Translate legacy arithmetic and sequence evidence through the checked prelude."""
from functools import cache
import json

from . import wire as w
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
    from .sequence import _sequence_declarations, _sequence_equality_declarations

    return (
        _arithmetic_declarations() + _order_declarations() + _sequence_declarations()
        + _logic_order_declarations() + _equality_declarations() + _sequence_equality_declarations()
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
    head = require(translator, name)
    if translator.declarations[name]["kind"] != "theorem":
        raise TranslationError(f"no checked native theorem for legacy law {name!r}")
    return Proof(w.app(head, *arguments), claim, level)


def legacy_translator(**options):
    """Build a translator with the checked arithmetic and sequence handlers."""
    return LegacyTranslator(
        sort_handlers={"int": _sort, "seq": _sort},
        term_handlers={"int": _literal, "value": _sequence, **dict.fromkeys(_OPERATIONS, _operation)},
        proof_handlers={"core_law": _law},
        abstract_globals=("Int.lt",),
        **options,
    )
