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
_INT_BINARY = _arrow(_INT, _arrow(_INT, _INT))


def _succ(n):
    return _app("Nat.succ", n)


def _nonneg(n):
    return _app("Int.nonneg", n)


def _negative(n):
    return _app("Int.negSucc", n)


def _nat_literal(value):
    term = _ZERO
    for _ in range(value):
        term = _succ(term)
    return term


def _int_literal(value):
    if value < 0:
        return _negative(_nat_literal(-value - 1))
    return _nonneg(_nat_literal(value))


def _nat_rec(result, zero, step, n):
    return _app("Nat.rec0", _lambda(_NAT, lambda _: result), zero, step, n)


def _nat_cases(result, zero, successor, n):
    return _nat_rec(
        result, zero, _lambda(_NAT, lambda k: _lambda(result, lambda _: successor(k))), n
    )


def _int_cases(result, positive, negative, value):
    return _app(
        "Int.rec0", _lambda(_INT, lambda _: result),
        _lambda(_NAT, positive), _lambda(_NAT, negative), value,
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


def _difference_step(a, previous):
    return _lambda(
        _NAT, lambda b: _nat_cases(_INT, _nonneg(_succ(a)), lambda k: _app(previous, k), b)
    )


def _difference(a, b):
    """Compute the canonical signed difference of two natural numbers."""
    return _app(
        _nat_rec(
            _arrow(_NAT, _INT),
            _lambda(_NAT, lambda m: _nat_cases(_INT, _nonneg(_ZERO), _negative, m)),
            _lambda(_NAT, lambda n: _lambda(_arrow(_NAT, _INT), lambda ih: _difference_step(n, ih))),
            a,
        ),
        b,
    )


def _int_neg(x):
    return _int_cases(
        _INT,
        lambda a: _nat_cases(_INT, _nonneg(_ZERO), _negative, a),
        lambda a: _nonneg(_succ(a)),
        x,
    )


def _int_add(x, y):
    return _int_cases(
        _INT,
        lambda a: _int_cases(
            _INT,
            lambda b: _nonneg(_app("Nat.add", a, b)),
            lambda b: _app("Int.difference", a, _succ(b)),
            y,
        ),
        lambda a: _int_cases(
            _INT,
            lambda b: _app("Int.difference", b, _succ(a)),
            lambda b: _negative(_succ(_app("Nat.add", a, b))),
            y,
        ),
        x,
    )


def _int_mul(x, y):
    return _int_cases(
        _INT,
        lambda a: _int_cases(
            _INT,
            lambda b: _nonneg(_app("Nat.mul", a, b)),
            lambda b: _app("Int.neg", _nonneg(_app("Nat.mul", a, _succ(b)))),
            y,
        ),
        lambda a: _int_cases(
            _INT,
            lambda b: _app("Int.neg", _nonneg(_app("Nat.mul", _succ(a), b))),
            lambda b: _nonneg(_app("Nat.mul", _succ(a), _succ(b))),
            y,
        ),
        x,
    )


def _divide_positive(n, divisor_predecessor):
    """Count complete blocks of size succ(divisor_predecessor) in n."""
    countdown_type = _arrow(_NAT, _NAT)
    count = _nat_rec(
        countdown_type,
        _lambda(_NAT, lambda _: _ZERO),
        _lambda(_NAT, lambda _: _lambda(
            countdown_type, lambda previous: _lambda(
                _NAT, lambda remaining: _nat_cases(
                    _NAT, _succ(_app(previous, divisor_predecessor)),
                    lambda k: _app(previous, k), remaining,
                )
            )
        )),
        n,
    )
    return _app(count, divisor_predecessor)


def _int_div(x, y):
    # The wire operation is total. Source translation must still reject a
    # literal zero divisor and establish nonzero divisors for program VCs.
    # Opposite signs use ceil(n/d) = 1 + floor((n-1)/d) for n > 0.
    return _int_cases(
        _INT,
        lambda a: _int_cases(
            _INT,
            lambda b: _nat_cases(
                _INT, _nonneg(_ZERO), lambda d: _nonneg(_app("Nat.divPos", a, d)), b,
            ),
            lambda d: _nat_cases(
                _INT, _nonneg(_ZERO), lambda k: _negative(_app("Nat.divPos", k, d)), a,
            ),
            y,
        ),
        lambda a: _int_cases(
            _INT,
            lambda b: _nat_cases(
                _INT, _nonneg(_ZERO), lambda d: _negative(_app("Nat.divPos", a, d)), b,
            ),
            lambda d: _nonneg(_app("Nat.divPos", _succ(a), d)),
            y,
        ),
        x,
    )


def _binary(identifier, domain, type_, body):
    return _definition(
        identifier, type_,
        _lambda(domain, lambda a: _lambda(domain, lambda b: body(a, b))),
    )


def _arithmetic_declarations():
    return [
        _inductive("Nat", [
            ("Nat.zero", (), ()),
            ("Nat.succ", (_NAT,), ()),
        ], eliminators=(0, 1)),
        _inductive("Int", [
            ("Int.nonneg", (_NAT,), ()),
            ("Int.negSucc", (_NAT,), ()),
        ], eliminators=(0, 1)),
        _binary("Nat.add", _NAT, _NAT_BINARY, _nat_add),
        _binary("Nat.mul", _NAT, _NAT_BINARY, _nat_mul),
        _binary("Nat.divPos", _NAT, _NAT_BINARY, _divide_positive),
        _binary("Int.difference", _NAT, _arrow(_NAT, _arrow(_NAT, _INT)), _difference),
        _definition("Int.neg", _arrow(_INT, _INT), _lambda(_INT, _int_neg)),
        _binary("Int.add", _INT, _INT_BINARY, _int_add),
        _binary("Int.sub", _INT, _INT_BINARY, lambda a, b: _app("Int.add", a, _app("Int.neg", b))),
        _binary("Int.mul", _INT, _INT_BINARY, _int_mul),
        _binary("Int.div", _INT, _INT_BINARY, _int_div),
    ]
