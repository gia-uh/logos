"""Translate fixed-parameter recursion definitions and their two proof rules."""
from . import wire as w
from .legacy_functions import _call
from .legacy_math import require
from .translate import Proof, TranslationError


def _bind_values(scope, parameters):
    for domain, level in parameters:
        scope = scope.value(domain, level)
    return scope


def _pieces(translator, entry, scope, parameters, integer):
    fixed = _bind_values(scope, parameters)
    recursor = entry["recursor"]
    return (
        translator.term(recursor["base"], fixed).term,
        translator.term(recursor["step"], _bind_values(fixed, [(integer, 0)] * 2)).term,
    )


def _bind_recursor(translator, entry, scope, parameters, result):
    integer = w.global_("Int")
    if not parameters or parameters[0] != (integer, 0) or result != (integer, 0):
        raise TranslationError("program recursor requires an integer index and result")
    base, step = _pieces(translator, entry, scope, parameters[1:], integer)
    step = w.lam(integer, w.lam(integer, step))
    fixed_count = len(parameters) - 1
    body = w.app(require(translator, "program.Int.rec"), w.lift(base, cutoff=fixed_count),
                 w.lift(step, cutoff=fixed_count), w.var(fixed_count))
    domains = [*translator._domains, *(domain for domain, _ in parameters)]
    name = f"program.recursor.{len(translator.legacy_functions)}"
    while name in translator._lemmas or name in translator._axioms:
        name += "."
    function = translator.add(w.definition(name, translator._close(integer, domains, w.pi),
                                           translator._close(body, domains, w.lam)))
    return function, tuple(name for name, _ in scope.symbols)


def _open(term, values):
    for index in range(len(values) - 1, -1, -1):
        term = w.instantiate(term, w.lift(values[index], index))
    return term


def _equation(translator, node, scope):
    id_ = node["id"]
    entry = next((entry for entry in translator.bundle.get("functions", ()) if entry["id"] == id_), None)
    if entry is None or entry.get("recursor") is None:
        raise TranslationError(f"unknown program recursor {id_!r}")
    syntax = node.get("parameters", [])
    if len(syntax) != len(entry["params"]) - 1:
        raise TranslationError(f"wrong fixed argument count for recursor {id_!r}")
    parameters = [translator.sort(tag, scope) for tag in entry["params"][1:]]
    values = [translator.term(argument, scope).term for argument in syntax]
    integer = w.global_("Int")
    base, step = _pieces(translator, entry, scope, parameters, integer)
    zero = {"tag": "int", "value": "0"}

    def application(index):
        return _call(translator, {"tag": "app", "id": id_, "args": [index, *syntax]}, scope)

    if node["tag"] == "recursor_base":
        left = application(zero)
        right = _open(base, values)
        return Proof(translator._refl(left), translator._equality(left, right), 0)

    index = node["argument"]
    premise = {"tag": "not", "operand": {"tag": "lt", "left": index, "right": zero}}
    guard = translator.proof(node["proof"], scope)
    translator._same(guard.type, translator.formula(premise, scope)[0])
    n = translator.term(index, scope).term
    next_index = {"tag": "add", "left": index, "right": {"tag": "int", "value": "1"}}
    left = application(next_index)
    right = _open(step, [*values, n, application(index).term])
    native_step = _open(w.lam(integer, w.lam(integer, step)), values)
    translator.logic.eliminate(translator.logic.equality(0), 0)
    translator.logic.eliminate(translator.logic.false(), 0)
    nonnegative = w.app(require(translator, "not_lt_zero_le"), n, guard.term)
    term = w.app(require(translator, "program.Int.recStep"), _open(base, values), native_step, n, nonnegative)
    return Proof(term, translator._equality(left, right), 0)
