"""Ordered v2 declarations for natural and signed integer arithmetic.

This module only builds explicit wire terms. The checker derives the
eliminator signatures and checks every definition and theorem.
"""


def _global(identifier):
    return {"tag": "global", "id": identifier}


def _universe(level=0):
    return {"tag": "universe", "level": level}


def _app(function, *arguments):
    if isinstance(function, str):
        function = _global(function)
    for argument in arguments:
        function = {"tag": "app", "function": function, "argument": argument}
    return function


def _binder(tag, domain, body):
    variable = {}

    def resolve(term, depth):
        if term is variable:
            return {"tag": "var", "index": depth}
        if not term:  # An outer binder will resolve its own placeholder.
            return term
        match term["tag"]:
            case "lambda" | "pi":
                return {
                    "tag": term["tag"],
                    "domain": resolve(term["domain"], depth),
                    "body": resolve(term["body"], depth + 1),
                }
            case "app":
                return _app(
                    resolve(term["function"], depth),
                    resolve(term["argument"], depth),
                )
            case _:
                return term

    return {"tag": tag, "domain": domain, "body": resolve(body(variable), 0)}


def _pi(domain, body):
    return _binder("pi", domain, body)


def _lambda(domain, body):
    return _binder("lambda", domain, body)


def _arrow(domain, codomain):
    return _pi(domain, lambda _: codomain)


def _definition(identifier, type_, body):
    return {"kind": "definition", "id": identifier, "type": type_, "body": body}


def _theorem(identifier, type_, body):
    return {"kind": "theorem", "id": identifier, "type": type_, "body": body}


def _inductive(identifier, constructors, *, indices=(), eliminators=(0,)):
    return {
        "kind": "inductive",
        "id": identifier,
        "parameters": [],
        "indices": list(indices),
        "sort": 0,
        "constructors": [
            {"id": name, "fields": list(fields), "indices": list(result)}
            for name, fields, result in constructors
        ],
        "eliminators": [
            {"id": f"{identifier}.rec{sort}", "sort": sort}
            for sort in eliminators
        ],
    }


_NAT = _global("Nat")
_INT = _global("Int")
_ZERO = _global("Nat.zero")
_NAT_BINARY = _arrow(_NAT, _arrow(_NAT, _NAT))


def _succ(n):
    return _app("Nat.succ", n)


def _nat_literal(value):
    term = _ZERO
    for _ in range(value):
        term = _succ(term)
    return term


def _int_literal(value):
    from .arithmetic_compact import _int_literal as compact_literal

    return compact_literal(value)


def _nat_rec(result, zero, step, n):
    return _app("Nat.rec0", _lambda(_NAT, lambda _: result), zero, step, n)


def _nat_cases(result, zero, successor, n, *, sort=0):
    return _app(
        f"Nat.rec{sort}", _lambda(_NAT, lambda _: result), zero,
        _lambda(_NAT, lambda k: _lambda(result, lambda _: successor(k))), n,
    )


def _nat_add(a, b):
    return _nat_rec(
        _NAT, a, _lambda(_NAT, lambda _: _lambda(_NAT, _succ)), b,
    )


def _nat_mul(a, b):
    return _nat_rec(
        _NAT, _ZERO,
        _lambda(_NAT, lambda _: _lambda(_NAT, lambda product: _app("Nat.add", a, product))),
        b,
    )


def _binary(identifier, domain, type_, body):
    return _definition(
        identifier, type_,
        _lambda(domain, lambda a: _lambda(domain, lambda b: body(a, b))),
    )


def _arithmetic_declarations():
    from .arithmetic_compact import _integer_declarations

    return [
        _inductive("Nat", [
            ("Nat.zero", (), ()),
            ("Nat.succ", (_NAT,), ()),
        ], eliminators=(0, 1)),
        _binary("Nat.add", _NAT, _NAT_BINARY, _nat_add),
        _binary("Nat.mul", _NAT, _NAT_BINARY, _nat_mul),
        *_integer_declarations(),
    ]


def _required_declarations(declarations, roots):
    """Keep the declaration blocks that supply the named roots and their references."""
    owners = {}
    for declaration in declarations:
        owners[declaration["id"]] = declaration
        for member in declaration.get("constructors", []) + declaration.get("eliminators", []):
            owners[member["id"]] = declaration

    def globals_in(value):
        if isinstance(value, dict):
            if value.get("tag") == "global":
                yield value["id"]
            else:
                for item in value.values():
                    yield from globals_in(item)
        elif isinstance(value, list):
            for item in value:
                yield from globals_in(item)

    needed = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name not in owners:
            continue  # Shared logic declarations may be supplied by the caller.
        declaration = owners[name]
        owner = declaration["id"]
        if owner not in needed:
            needed.add(owner)
            pending.extend(globals_in(declaration))
    return [declaration for declaration in declarations if declaration["id"] in needed]
