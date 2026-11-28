"""Checked ring equations for the compact integer operations."""

from .arithmetic import _app, _arrow, _global, _lambda, _pi, _theorem, _universe
from .arithmetic_compact import (
    _DIGIT, _MAGNITUDE, _POSITIVE, _digit, _magnitude_literal, _positive,
    _positive_induct, _positive_literal, _curried_definition, _magnitude_cases,
)
from .arithmetic_induction import _eq, _refl, _transport


def _mag_add(a, b):
    return _app("Magnitude.add", a, b)


def _add_low(a, b, high):
    return _app("Magnitude.addLow", a, b, high)


def _digit_add_comm():
    result = _global("Digit.result")

    def claim(a, b):
        return _eq(result, _app("Digit.add", a, b), _app("Digit.add", b, a))

    def branch(a, b):
        # With one operand fixed, the two table lookups reduce to this row.
        row = _app(
            "Digit.rec0", _lambda(_DIGIT, lambda _: result),
            *[_app("Digit.withCarry" if a + d >= 8 else "Digit.noCarry", _digit((a + d) % 8))
              for d in range(8)], b,
        )
        return _refl(result, row)

    return _theorem(
        "Digit.addComm", _pi(_DIGIT, lambda a: _pi(_DIGIT, lambda b: claim(a, b))),
        _lambda(_DIGIT, lambda a: _lambda(_DIGIT, lambda b: _app(
            "Digit.rec0", _lambda(_DIGIT, lambda d: claim(d, b)),
            *[branch(d, b) for d in range(8)], a,
        ))),
    )


def _binary_congruence():
    def bind(make, build):
        return make(_universe(), lambda a: make(_universe(), lambda b: make(
            _universe(), lambda c: make(_arrow(a, _arrow(b, c)), lambda f: make(
                a, lambda x: make(a, lambda y: make(
                    b, lambda u: make(b, lambda v: build(a, b, c, f, x, y, u, v)),
                )),
            )),
        )))

    def claim(a, b, c, f, x, y, u, v):
        return _arrow(_eq(a, x, y), _arrow(_eq(b, u, v), _eq(c, _app(f, x, u), _app(f, y, v))))

    def proof(a, b, c, f, x, y, u, v):
        start = _app(f, x, u)
        return _lambda(_eq(a, x, y), lambda first: _lambda(_eq(b, u, v), lambda second: _transport(
            b, u, v, second, lambda w: _eq(c, start, _app(f, y, w)),
            _transport(a, x, y, first, lambda z: _eq(c, start, _app(f, z, u)), _refl(c, start)),
        )))

    return _theorem("Ring.binaryCongruence", bind(_pi, claim), bind(_lambda, proof))


def _add_low_comm():
    result = _global("Digit.result")

    def claim(a, b, x, y):
        return _arrow(_eq(_MAGNITUDE, x, y), _eq(_MAGNITUDE, _add_low(a, b, x), _add_low(b, a, y)))

    def combine(operation, high):
        return _app(
            "Digit.result.rec0", _lambda(result, lambda _: _MAGNITUDE),
            _lambda(_DIGIT, lambda d: _app("Magnitude.joinDigit", d, high)),
            _lambda(_DIGIT, lambda d: _app("Magnitude.joinDigit", d, _app("Magnitude.succ", high))),
            operation,
        )

    def proof(a, b, x, y):
        return _app(
            "Ring.binaryCongruence", result, _MAGNITUDE, _MAGNITUDE,
            _lambda(result, lambda operation: _lambda(_MAGNITUDE, lambda high: combine(operation, high))),
            _app("Digit.add", a, b), _app("Digit.add", b, a), x, y, _app("Digit.addComm", a, b),
        )

    def bind(make, build):
        return make(_DIGIT, lambda a: make(_DIGIT, lambda b: make(
            _MAGNITUDE, lambda x: make(_MAGNITUDE, lambda y: build(a, b, x, y)),
        )))

    return _theorem("Magnitude.addLowComm", bind(_pi, claim), bind(_lambda, proof))


_LOW_SUM = _arrow(_DIGIT, _arrow(_DIGIT, _arrow(_MAGNITUDE, _MAGNITUDE)))


def _low_swap_type(f):
    return _pi(_DIGIT, lambda d: _pi(_DIGIT, lambda e: _pi(_MAGNITUDE, lambda x: _pi(
        _MAGNITUDE, lambda y: _arrow(_eq(_MAGNITUDE, x, y), _eq(_MAGNITUDE, _app(f, d, e, x), _app(f, e, d, y))),
    ))))


def _positive_add_by_low():
    result = _arrow(_MAGNITUDE, _MAGNITUDE)
    zero = _magnitude_literal(0)

    def add(low_sum, p, q):
        def combine(low, at_zero, add_high):
            return _lambda(_MAGNITUDE, lambda right: _magnitude_cases(
                _MAGNITUDE, at_zero, lambda positive: _app(
                    low_sum, low, _app("Positive.low", positive), add_high(_app("Positive.high", positive)),
                ), right,
            ))

        terminal = _lambda(_DIGIT, lambda low: combine(low, _app("Magnitude.joinDigit", low, zero), lambda x: x))
        step = _lambda(_DIGIT, lambda low: _lambda(_POSITIVE, lambda high: _lambda(
            result, lambda ih: combine(low, _positive(_app("Positive.more", low, high)), lambda x: _app(ih, x)),
        )))
        return _app("Positive.fold", result, p, terminal, step, q)

    def zero_claim(low_sum, p):
        return _eq(_MAGNITUDE, _app("Ring.positiveAddByLow", low_sum, p, zero), _positive(p))

    return [
        _curried_definition("Ring.positiveAddByLow", (_LOW_SUM, _POSITIVE, _MAGNITUDE), _MAGNITUDE, add),
        _theorem(
            "Ring.positiveAddZeroByLow", _pi(_LOW_SUM, lambda f: _pi(_POSITIVE, lambda p: zero_claim(f, p))),
            _lambda(_LOW_SUM, lambda f: _lambda(_POSITIVE, lambda p: _positive_induct(
                lambda q: zero_claim(f, q), [_refl(_MAGNITUDE, _magnitude_literal(d)) for d in range(1, 8)],
                lambda low, high, _: _refl(_MAGNITUDE, _positive(_app("Positive.more", low, high))), p,
            ))),
        ),
    ]


def _magnitude_plus(f, a, b):
    return _app("Ring.magnitudeAddByLow", f, a, b)


def _positive_parts(p):
    return _app("Positive.low", p), _app("Positive.high", p)


def _radix_equations():
    zero = _magnitude_literal(0)

    def at_zero(f, m):
        return _eq(_MAGNITUDE, _magnitude_plus(f, m, zero), m)

    def unfold(f, p, q):
        d, x = _positive_parts(p)
        e, y = _positive_parts(q)
        return _eq(_MAGNITUDE, _magnitude_plus(f, _positive(p), _positive(q)),
                   _app(f, d, e, _magnitude_plus(f, x, y)))

    def unfold_proof(f, p, q):
        e, y = _positive_parts(q)
        return _positive_induct(
            lambda n: unfold(f, n, q),
            [_refl(_MAGNITUDE, _app(f, _digit(d), e, y)) for d in range(1, 8)],
            lambda d, x, _: _refl(_MAGNITUDE, _app(f, d, e, _magnitude_plus(f, _positive(x), y))), p,
        )

    return [
        _curried_definition("Ring.magnitudeAddByLow", (_LOW_SUM, _MAGNITUDE, _MAGNITUDE), _MAGNITUDE,
                            lambda f, a, b: _magnitude_cases(
                                _MAGNITUDE, b, lambda p: _app("Ring.positiveAddByLow", f, p, b), a,
                            )),
        _theorem(
            "Ring.magnitudeAddZeroByLow", _pi(_LOW_SUM, lambda f: _pi(_MAGNITUDE, lambda m: at_zero(f, m))),
            _lambda(_LOW_SUM, lambda f: _lambda(_MAGNITUDE, lambda m: _app(
                "Magnitude.rec0", _lambda(_MAGNITUDE, lambda n: at_zero(f, n)), _refl(_MAGNITUDE, zero),
                _lambda(_POSITIVE, lambda p: _app("Ring.positiveAddZeroByLow", f, p)), m,
            ))),
        ),
        _theorem(
            "Ring.radixAddEquation",
            _pi(_LOW_SUM, lambda f: _pi(_POSITIVE, lambda p: _pi(_POSITIVE, lambda q: unfold(f, p, q)))),
            _lambda(_LOW_SUM, lambda f: _lambda(_POSITIVE, lambda p: _lambda(_POSITIVE, lambda q: unfold_proof(f, p, q)))),
        ),
    ]


def _magnitude_chain():
    def bind(make, build):
        return make(_MAGNITUDE, lambda a: make(_MAGNITUDE, lambda b: make(
            _MAGNITUDE, lambda c: make(_MAGNITUDE, lambda d: build(a, b, c, d)),
        )))

    def claim(a, b, c, d):
        return _arrow(_eq(_MAGNITUDE, a, b), _arrow(_eq(_MAGNITUDE, b, c), _arrow(
            _eq(_MAGNITUDE, d, c), _eq(_MAGNITUDE, a, d),
        )))

    def proof(a, b, c, d):
        return _lambda(_eq(_MAGNITUDE, a, b), lambda left: _lambda(
            _eq(_MAGNITUDE, b, c), lambda middle: _lambda(_eq(_MAGNITUDE, d, c), lambda right: _transport(
                _MAGNITUDE, c, d, _app("Magnitude.eqSymm", d, c, right),
                lambda x: _eq(_MAGNITUDE, a, x),
                _transport(_MAGNITUDE, b, c, middle, lambda x: _eq(_MAGNITUDE, a, x), left),
            )),
        ))

    return _theorem("Ring.magnitudeChain", bind(_pi, claim), bind(_lambda, proof))


_MAG_SUM = _arrow(_MAGNITUDE, _arrow(_MAGNITUDE, _MAGNITUDE))


def _radix_commutativity():
    zero = _magnitude_literal(0)

    def left(add):
        return _pi(_MAGNITUDE, lambda m: _eq(_MAGNITUDE, _app(add, zero, m), m))

    def right(add):
        return _pi(_MAGNITUDE, lambda m: _eq(_MAGNITUDE, _app(add, m, zero), m))

    def equation(add, f):
        def claim(p, q):
            d, x = _positive_parts(p)
            e, y = _positive_parts(q)
            return _eq(_MAGNITUDE, _app(add, _positive(p), _positive(q)), _app(f, d, e, _app(add, x, y)))

        return _pi(_POSITIVE, lambda p: _pi(_POSITIVE, lambda q: claim(p, q)))

    def claim(add, a, b):
        return _eq(_MAGNITUDE, _app(add, a, b), _app(add, b, a))

    def arguments(make, build):
        return make(_MAG_SUM, lambda add: make(_LOW_SUM, lambda f: make(
            left(add), lambda l: make(right(add), lambda r: make(
                equation(add, f), lambda unfold: make(_low_swap_type(f), lambda swap: build(add, f, l, r, unfold, swap)),
            )),
        )))

    def proof(add, f, at_left, at_right, unfold, swap):
        def base(m, *, zero_first):
            left, right = (zero, m) if zero_first else (m, zero)
            first, second = (at_left, at_right) if zero_first else (at_right, at_left)
            return _app(
                "Ring.magnitudeChain", _app(add, left, right), m, m, _app(add, right, left),
                _app(first, m), _refl(_MAGNITUDE, m), _app(second, m),
            )

        def step(p, q):
            d, x = _positive_parts(p)
            e, y = _positive_parts(q)
            xy, yx = _app(add, x, y), _app(add, y, x)
            return _lambda(claim(add, x, y), lambda path: _app(
                "Ring.magnitudeChain", _app(add, _positive(p), _positive(q)), _app(f, d, e, xy),
                _app(f, e, d, yx), _app(add, _positive(q), _positive(p)),
                _app(unfold, p, q), _app(swap, d, e, xy, yx, path), _app(unfold, q, p),
            ))

        def right_cases(a, at_zero, at_positive, b):
            return _app("Magnitude.rec0", _lambda(_MAGNITUDE, lambda n: claim(add, a, n)),
                        at_zero, _lambda(_POSITIVE, at_positive), b)

        return _lambda(_MAGNITUDE, lambda a: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, lambda n: _pi(_MAGNITUDE, lambda b: claim(add, n, b))),
            _lambda(_MAGNITUDE, lambda b: base(b, zero_first=True)),
            _lambda(_POSITIVE, lambda p: _lambda(_MAGNITUDE, lambda b: right_cases(
                _positive(p), base(_positive(p), zero_first=False),
                lambda q: _app(
                    "Ring.positivePairInduction",
                    _lambda(_MAGNITUDE, lambda x: _lambda(_MAGNITUDE, lambda y: claim(add, x, y))),
                    _lambda(_MAGNITUDE, lambda m: base(m, zero_first=True)),
                    _lambda(_MAGNITUDE, lambda m: base(m, zero_first=False)),
                    _lambda(_POSITIVE, lambda x: _lambda(_POSITIVE, lambda y: step(x, y))), p, q,
                ), b,
            ))), a,
        ))

    return _theorem(
        "Ring.radixCommutativity", arguments(_pi, lambda add, *_: _pi(
            _MAGNITUDE, lambda a: _pi(_MAGNITUDE, lambda b: claim(add, a, b)),
        )), arguments(_lambda, proof),
    )


def _positive_pair_induction():
    zero = _magnitude_literal(0)
    relation = _arrow(_MAGNITUDE, _arrow(_MAGNITUDE, _universe()))

    def result(r):
        return _pi(_POSITIVE, lambda p: _pi(_POSITIVE, lambda q: _app(r, _positive(p), _positive(q))))

    def left(r):
        return _pi(_MAGNITUDE, lambda m: _app(r, zero, m))

    def right(r):
        return _pi(_MAGNITUDE, lambda m: _app(r, m, zero))

    def lift(r):
        return _pi(_POSITIVE, lambda p: _pi(_POSITIVE, lambda q: _arrow(
            _app(r, _positive_parts(p)[1], _positive_parts(q)[1]), _app(r, _positive(p), _positive(q)),
        )))

    def induct(r, at_left, at_right, step, p):
        def terminal(d, q):
            return _app(step, _positive_literal(d), q, _app(at_left, _positive_parts(q)[1]))

        def more(d, high, ih):
            p = _app("Positive.more", d, high)

            def proof(q):
                path = _positive_induct(
                    lambda n: _app(r, _positive(high), _positive_parts(n)[1]),
                    [_app(at_right, _positive(high))] * 7,
                    lambda low, other, _: _app(ih, other), q,
                )
                return _app(step, p, q, path)

            return _lambda(_POSITIVE, proof)

        return _positive_induct(
            lambda n: _pi(_POSITIVE, lambda q: _app(r, _positive(n), _positive(q))),
            [_lambda(_POSITIVE, lambda q: terminal(d, q)) for d in range(1, 8)], more, p,
        )

    return _theorem(
        "Ring.positivePairInduction",
        _pi(relation, lambda r: _arrow(left(r), _arrow(right(r), _arrow(lift(r), result(r))))),
        _lambda(relation, lambda r: _lambda(left(r), lambda a: _lambda(right(r), lambda b: _lambda(
            lift(r), lambda f: _lambda(_POSITIVE, lambda p: induct(r, a, b, f, p)),
        )))),
    )


def _magnitude_comm_type(add):
    return _pi(_MAGNITUDE, lambda a: _pi(_MAGNITUDE, lambda b: _eq(
        _MAGNITUDE, _app(add, a, b), _app(add, b, a),
    )))


def _magnitude_add_comm():
    f = _global("Magnitude.addLow")
    actual = _global("Magnitude.add")

    def by_low(f):
        return _app("Ring.magnitudeAddByLow", f)

    return [
        _theorem("Ring.magnitudeAddCommByLow", _pi(_LOW_SUM, lambda f: _arrow(
            _low_swap_type(f), _magnitude_comm_type(by_low(f)),
        )), _lambda(_LOW_SUM, lambda f: _lambda(_low_swap_type(f), lambda swap: _app(
            "Ring.radixCommutativity", by_low(f), f, _lambda(_MAGNITUDE, lambda m: _refl(_MAGNITUDE, m)),
            _app("Ring.magnitudeAddZeroByLow", f), _app("Ring.radixAddEquation", f), swap,
        )))),
        _theorem("Magnitude.addComm", _magnitude_comm_type(actual), _app(
            "Ring.magnitudeAddCommByLow", f, _global("Magnitude.addLowComm"),
        )),
    ]


def _ring_law_declarations():
    return [
        _digit_add_comm(), _binary_congruence(), _add_low_comm(), *_positive_add_by_low(), *_radix_equations(),
        _magnitude_chain(), _positive_pair_induction(), _radix_commutativity(),
        *_magnitude_add_comm(),
    ]
