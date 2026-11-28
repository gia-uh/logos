"""Native construction and projections for the legacy sequence/integer sort."""
from . import wire as w
from .translate import TranslationError, TypedTerm


_PAIR = w.global_("Legacy.SeqIntPair")
_MAKE = w.global_("Legacy.SeqIntPair.make")
_ELIM = w.global_("Legacy.SeqIntPair.elim")


def _pair_sort(translator, _name, scope):
    sequence, _ = translator.sort("seq", scope)
    integer, _ = translator.sort("int", scope)
    translator.add(w.inductive(
        _PAIR["id"], [], [], 0,
        [{"id": _MAKE["id"], "fields": [sequence, integer], "indices": []}],
        [{"id": _ELIM["id"], "sort": 0}],
    ))
    return _PAIR, 0


def _pair_value(translator, node, scope):
    pair, _ = translator.sort("pair", scope)
    operation = node["op"]
    arguments = [translator.term(arg, scope) for arg in node["args"]]
    sequence, _ = translator.sort("seq", scope)
    integer, _ = translator.sort("int", scope)
    if operation == "pair":
        if len(arguments) != 2 or [arg.type for arg in arguments] != [sequence, integer]:
            raise TranslationError("legacy pair requires a sequence and an integer")
        return TypedTerm(w.app(_MAKE, *(arg.term for arg in arguments)), pair, 0)
    if len(arguments) != 1 or arguments[0].type != pair:
        raise TranslationError("legacy pair projection requires a pair")
    first = operation == "first"
    target = sequence if first else integer
    method = w.lam(sequence, w.lam(integer, w.var(int(first))))
    projection = translator.add(w.definition(
        f"{_PAIR['id']}.{operation}", w.pi(pair, target),
        w.lam(pair, w.app(_ELIM, w.lam(pair, target), method, w.var(0))),
    ))
    return TypedTerm(w.app(projection, arguments[0].term), target, 0)
