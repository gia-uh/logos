"""The archived sequence laws, with their original parameter and premise order."""
from . import wire as w
from .translate import Proof, TranslationError, _decimal


_SEQUENCE_LAW_ARITY = {
    "seq_concat_len": 2,
    "seq_concat_left_at": 3,
    "seq_concat_right_at": 3,
    "seq_slice_len": 3,
    "seq_slice_at": 4,
}


def _sequence_claim(name, args):
    def binary(tag, left, right):
        return {"tag": tag, "left": left, "right": right}

    def length(seq):
        return {"tag": "len", "seq": seq}

    def nth(seq, index):
        return {"tag": "nth", "seq": seq, "index": index}

    def value(op, *args):
        return {"tag": "value", "op": op, "args": list(args)}

    def in_range(index, stop):
        return binary("and", binary("le", {"tag": "int", "value": "0"}, index),
                      binary("lt", index, stop))

    xs, second, *rest = args
    if name.startswith("seq_concat_"):
        joined = value("concat", xs, second)
        if name == "seq_concat_len":
            return binary("eq", length(joined), binary("add", length(xs), length(second)))
        index, = rest
        if name == "seq_concat_left_at":
            return binary("implies", in_range(index, length(xs)),
                          binary("eq", nth(joined, index), nth(xs, index)))
        shifted = binary("add", length(xs), index)
        return binary("implies", in_range(index, length(second)),
                      binary("eq", nth(joined, shifted), nth(second, index)))
    lower = second
    upper, *rest = rest
    zero = {"tag": "int", "value": "0"}
    bounds = binary("and", binary("and", binary("le", zero, lower), binary("le", lower, upper)),
                    binary("le", upper, length(xs)))
    sliced = value("slice", xs, lower, upper)
    distance = binary("sub", upper, lower)
    if name == "seq_slice_len":
        return binary("implies", bounds, binary("eq", length(sliced), distance))
    index, = rest
    equation = binary("eq", nth(sliced, index), nth(xs, binary("add", lower, index)))
    return binary("implies", bounds, binary("implies", in_range(index, distance), equation))


def _sequence_law(translator, node, scope, require):
    name, args = node["id"], node["args"]
    if len(args) != _SEQUENCE_LAW_ARITY[name]:
        raise TranslationError(f"wrong argument count for legacy {name}")
    syntax = _sequence_claim(name, args)
    claim, level = translator.formula(syntax, scope)

    def singleton(term):
        return term["tag"] == "value" and term["op"] == "singleton" and len(term["args"]) == 1

    def zero(term):
        return term["tag"] == "int" and _decimal(term["value"]) == 0

    def has_root(id_):
        return any(item["id"] == id_ for item in translator.math_registry())

    if name == "seq_concat_len":
        left, right = args
        if singleton(right):
            name, args = "Seq.concatLengthRightSingleton", [left, right["args"][0]]
        elif singleton(left) and has_root("Seq.concatLengthLeftSingleton"):
            name, args = "Seq.concatLengthLeftSingleton", [left["args"][0], right]
    elif name == "seq_concat_left_at" and zero(args[2]) and has_root("Seq.concatLeftAtZero"):
        name, args = "Seq.concatLeftAtZero", args[:2]
    elif name == "seq_concat_right_at" and zero(args[2]):
        premise, _ = translator.formula(syntax["left"], scope)
        left, right = (translator.term(arg, scope).term for arg in args[:2])
        equation = w.app(require(translator, "Seq.concatNthBoundary"), left, right)
        return Proof(w.lam(premise, w.lift(equation)), claim, level)
    elif name == "seq_slice_len":
        xs, lower, upper = args
        if zero(lower) and upper == {"tag": "len", "seq": xs} and has_root("Seq.sliceLengthWhole"):
            name, args = "Seq.sliceLengthWhole", [xs]
    values = [translator.term(arg, scope).term for arg in args]
    return Proof(w.app(require(translator, name), *values), claim, level)
