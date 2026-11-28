"""Canonical radix-8 constructors for large signed integer wire terms.

Positive magnitudes have a nonzero most significant digit. Each extension
adds one low digit, so a SHA-256 integer fits in 86 digit levels.
"""

from .arithmetic import _app, _arrow, _definition, _global, _inductive, _lambda

_DIGIT = _global("Digit")
_POSITIVE = _global("Positive")
_MAGNITUDE = _global("Magnitude")
_INT = _global("Int")


def _digit(value):
    return _global(f"Digit.{value}")


def _positive_literal(value):
    low_digits = []
    while value >= 8:
        value, low = divmod(value, 8)
        low_digits.append(low)
    result = _global(f"Positive.last{value}")
    for digit in reversed(low_digits):
        result = _app("Positive.more", _digit(digit), result)
    return result


def _magnitude_literal(value):
    if value == 0:
        return _global("Magnitude.zero")
    return _app("Magnitude.positive", _positive_literal(value))


def _int_literal(value):
    if value < 0:
        return _app("Int.negSucc", _magnitude_literal(-value - 1))
    return _app("Int.nonneg", _magnitude_literal(value))


def _compact_declarations():
    return [
        _inductive("Digit", [(f"Digit.{n}", (), ()) for n in range(8)], eliminators=(0, 1)),
        _inductive("Positive", [
            *[(f"Positive.last{n}", (), ()) for n in range(1, 8)],
            ("Positive.more", (_DIGIT, _POSITIVE), ()),
        ], eliminators=(0, 1)),
        _inductive("Magnitude", [
            ("Magnitude.zero", (), ()),
            ("Magnitude.positive", (_POSITIVE,), ()),
        ], eliminators=(0, 1)),
        _inductive("Int", [
            ("Int.nonneg", (_MAGNITUDE,), ()),
            ("Int.negSucc", (_MAGNITUDE,), ()),
        ], eliminators=(0, 1)),
    ]


def _digit_cases(result, digit, cases):
    return _app("Digit.rec0", _lambda(_DIGIT, lambda _: result), *cases, digit)


def _positive_induct(motive, last, more, value):
    return _app(
        "Positive.rec0", _lambda(_POSITIVE, motive), *last,
        _lambda(_DIGIT, lambda low: _lambda(_POSITIVE, lambda high: _lambda(
            motive(high), lambda ih: more(low, high, ih),
        ))),
        value,
    )


def _magnitude_cases(result, zero, positive, value):
    return _app(
        "Magnitude.rec0", _lambda(_MAGNITUDE, lambda _: result),
        zero, _lambda(_POSITIVE, positive), value,
    )


def _positive(value):
    return _app("Magnitude.positive", value)


def _positive_succ(value):
    def more(low, high, ih):
        return _digit_cases(_POSITIVE, low, [
            *[_app("Positive.more", _digit(d + 1), high) for d in range(7)],
            _app("Positive.more", _digit(0), ih),
        ])

    return _positive_induct(
        lambda _: _POSITIVE,
        [_positive_literal(d + 1) for d in range(1, 8)],
        more, value,
    )


def _join_digit(low, high):
    """Push a low digit, handling the possible loss of the last high digit."""
    return _magnitude_cases(
        _MAGNITUDE,
        _digit_cases(_MAGNITUDE, low, [_magnitude_literal(d) for d in range(8)]),
        lambda p: _positive(_app("Positive.more", low, p)),
        high,
    )


def _positive_pred(value):
    def more(low, high, ih):
        return _digit_cases(_MAGNITUDE, low, [
            _app("Magnitude.joinDigit", _digit(7), ih),
            *[_positive(_app("Positive.more", _digit(d - 1), high)) for d in range(1, 8)],
        ])

    return _positive_induct(
        lambda _: _MAGNITUDE,
        [_magnitude_literal(d - 1) for d in range(1, 8)],
        more, value,
    )


def _magnitude_succ(value):
    return _magnitude_cases(
        _MAGNITUDE, _magnitude_literal(1),
        lambda p: _positive(_app("Positive.succ", p)), value,
    )


def _magnitude_pred(value):
    return _magnitude_cases(
        _MAGNITUDE, _magnitude_literal(0),
        lambda p: _app("Positive.pred", p), value,
    )


def _int_cases(result, nonneg, negative, value):
    return _app(
        "Int.rec0", _lambda(_INT, lambda _: result),
        _lambda(_MAGNITUDE, nonneg), _lambda(_MAGNITUDE, negative),
        value,
    )


def _int_succ(value):
    return _int_cases(
        _INT,
        lambda n: _app("Int.nonneg", _app("Magnitude.succ", n)),
        lambda n: _magnitude_cases(
            _INT, _int_literal(0),
            lambda p: _app("Int.negSucc", _app("Positive.pred", p)), n,
        ),
        value,
    )


def _int_pred(value):
    return _int_cases(
        _INT,
        lambda n: _magnitude_cases(
            _INT, _int_literal(-1),
            lambda p: _app("Int.nonneg", _app("Positive.pred", p)), n,
        ),
        lambda n: _app("Int.negSucc", _app("Magnitude.succ", n)),
        value,
    )


def _int_neg(value):
    return _int_cases(
        _INT,
        lambda n: _magnitude_cases(
            _INT, _int_literal(0),
            lambda p: _app("Int.negSucc", _app("Positive.pred", p)), n,
        ),
        lambda n: _app("Int.nonneg", _app("Magnitude.succ", n)),
        value,
    )


def _compact_step_declarations():
    return [
        _definition("Positive.succ", _arrow(_POSITIVE, _POSITIVE), _lambda(_POSITIVE, _positive_succ)),
        _definition(
            "Magnitude.joinDigit", _arrow(_DIGIT, _arrow(_MAGNITUDE, _MAGNITUDE)),
            _lambda(_DIGIT, lambda d: _lambda(_MAGNITUDE, lambda m: _join_digit(d, m))),
        ),
        _definition("Positive.pred", _arrow(_POSITIVE, _MAGNITUDE), _lambda(_POSITIVE, _positive_pred)),
        _definition("Magnitude.succ", _arrow(_MAGNITUDE, _MAGNITUDE), _lambda(_MAGNITUDE, _magnitude_succ)),
        _definition("Magnitude.pred", _arrow(_MAGNITUDE, _MAGNITUDE), _lambda(_MAGNITUDE, _magnitude_pred)),
        _definition("Int.succ", _arrow(_INT, _INT), _lambda(_INT, _int_succ)),
        _definition("Int.pred", _arrow(_INT, _INT), _lambda(_INT, _int_pred)),
        _definition("Int.neg", _arrow(_INT, _INT), _lambda(_INT, _int_neg)),
    ]


def _positive_low(value):
    return _positive_induct(
        lambda _: _DIGIT, [_digit(n) for n in range(1, 8)],
        lambda low, _, ih: low, value,
    )


def _positive_high(value):
    return _positive_induct(
        lambda _: _MAGNITUDE, [_magnitude_literal(0)] * 7,
        lambda low, high, ih: _positive(high), value,
    )


def _digit_pair_table(result, left, right, build):
    return _digit_cases(result, left, [
        _digit_cases(result, right, [build(a, b) for b in range(8)])
        for a in range(8)
    ])


def _add_low(left, right, high):
    def join(a, b):
        carry, low = divmod(a + b, 8)
        return _app(
            "Magnitude.joinDigit", _digit(low),
            _app("Magnitude.succ", high) if carry else high,
        )

    return _digit_pair_table(_MAGNITUDE, left, right, join)


def _add_positive(a, b):
    result = _arrow(_MAGNITUDE, _MAGNITUDE)

    def combine(low_a, zero_b, add_high):
        return _lambda(_MAGNITUDE, lambda right: _magnitude_cases(
            _MAGNITUDE, zero_b,
            lambda p: _app(
                "Magnitude.addLow", low_a, _app("Positive.low", p),
                add_high(_app("Positive.high", p)),
            ),
            right,
        ))

    return _app(_positive_induct(
        lambda _: result,
        [combine(_digit(n), _magnitude_literal(n), lambda x: x) for n in range(1, 8)],
        lambda low, high, ih: combine(
            low, _positive(_app("Positive.more", low, high)), lambda x: _app(ih, x),
        ),
        a,
    ), b)


def _add_magnitude(a, b):
    return _magnitude_cases(
        _MAGNITUDE, b, lambda p: _app("Positive.add", p, b), a,
    )


def _push_signed_low(low, high):
    def push(sign, digit, n):
        return _app(sign, _app("Magnitude.joinDigit", digit, n))

    complement = _digit_cases(_DIGIT, low, [_digit(7 - d) for d in range(8)])
    return _int_cases(
        _INT, lambda n: push("Int.nonneg", low, n),
        lambda n: push("Int.negSucc", complement, n),
        high,
    )


def _subtract_low(left, right, high):
    def join(a, b):
        borrow, low = divmod(a - b, 8)
        return _app("Int.pushLow", _digit(low), _app("Int.pred", high) if borrow else high)

    return _digit_pair_table(_INT, left, right, join)


def _difference_positive(a, b):
    result = _arrow(_MAGNITUDE, _INT)

    def combine(low_a, zero_b, subtract_high):
        return _lambda(_MAGNITUDE, lambda right: _magnitude_cases(
            _INT, _app("Int.nonneg", zero_b),
            lambda p: _app(
                "Int.subtractLow", low_a, _app("Positive.low", p),
                subtract_high(_app("Positive.high", p)),
            ),
            right,
        ))

    return _app(_positive_induct(
        lambda _: result,
        [
            combine(_digit(n), _magnitude_literal(n), lambda x: _app("Int.neg", _app("Int.nonneg", x)))
            for n in range(1, 8)
        ],
        lambda low, high, ih: combine(
            low, _positive(_app("Positive.more", low, high)), lambda x: _app(ih, x),
        ),
        a,
    ), b)


def _difference(a, b):
    return _magnitude_cases(
        _INT, _app("Int.neg", _app("Int.nonneg", b)),
        lambda p: _app("Positive.difference", p, b), a,
    )


def _add_int_general(a, b):
    return _int_cases(
        _INT,
        lambda x: _int_cases(
            _INT,
            lambda y: _app("Int.nonneg", _app("Magnitude.add", x, y)),
            lambda y: _app("Int.pred", _app("Int.difference", x, y)),
            b,
        ),
        lambda x: _int_cases(
            _INT,
            lambda y: _app("Int.pred", _app("Int.difference", y, x)),
            lambda y: _app("Int.negSucc", _app("Magnitude.succ", _app("Magnitude.add", x, y))),
            b,
        ),
        a,
    )


def _add_int(a, b):
    general = _app("Int.addGeneral", a, b)

    return _int_cases(
        _INT,
        lambda n: _magnitude_cases(
            _INT, a,
            lambda p: _positive_induct(
                lambda _: _INT, [_app("Int.succ", a), *([general] * 6)],
                lambda low, high, ih: general, p,
            ),
            n,
        ),
        lambda _: general, b,
    )


def _curried_definition(identifier, arguments, result, build):
    type_ = result
    for domain in reversed(arguments):
        type_ = _arrow(domain, type_)

    def abstract(index, values):
        if index == len(arguments):
            return build(*values)
        return _lambda(arguments[index], lambda value: abstract(index + 1, (*values, value)))

    return _definition(identifier, type_, abstract(0, ()))


def _compact_add_declarations():
    return [
        _curried_definition("Positive.low", (_POSITIVE,), _DIGIT, _positive_low),
        _curried_definition("Positive.high", (_POSITIVE,), _MAGNITUDE, _positive_high),
        _curried_definition("Magnitude.addLow", (_DIGIT, _DIGIT, _MAGNITUDE), _MAGNITUDE, _add_low),
        _curried_definition("Positive.add", (_POSITIVE, _MAGNITUDE), _MAGNITUDE, _add_positive),
        _curried_definition("Magnitude.add", (_MAGNITUDE, _MAGNITUDE), _MAGNITUDE, _add_magnitude),
        _curried_definition("Int.pushLow", (_DIGIT, _INT), _INT, _push_signed_low),
        _curried_definition("Int.subtractLow", (_DIGIT, _DIGIT, _INT), _INT, _subtract_low),
        _curried_definition("Positive.difference", (_POSITIVE, _MAGNITUDE), _INT, _difference_positive),
        _curried_definition("Int.difference", (_MAGNITUDE, _MAGNITUDE), _INT, _difference),
        _curried_definition("Int.addGeneral", (_INT, _INT), _INT, _add_int_general),
        _curried_definition("Int.add", (_INT, _INT), _INT, _add_int),
        _curried_definition("Int.sub", (_INT, _INT), _INT, lambda a, b: _app("Int.add", a, _app("Int.neg", b))),
    ]


def _scale_digit(digit, m):
    multiples = [_magnitude_literal(0), m]
    for _ in range(2, 8):
        multiples.append(_app("Magnitude.add", multiples[-1], m))
    return _digit_cases(_MAGNITUDE, digit, multiples)


def _mul_magnitude(a, b):
    def product(low, high_product):
        return _app(
            "Magnitude.add", _app("Magnitude.scaleDigit", low, b),
            _app("Magnitude.joinDigit", _digit(0), high_product),
        )

    return _magnitude_cases(
        _MAGNITUDE, _magnitude_literal(0),
        lambda p: _positive_induct(
            lambda _: _MAGNITUDE,
            [_app("Magnitude.scaleDigit", _digit(n), b) for n in range(1, 8)],
            lambda low, high, ih: product(low, ih), p,
        ), a,
    )


def _multiply_with_magnitudes(negative, x, y):
    product = _app("Int.nonneg", _app("Magnitude.mul", x, y))
    return _app("Int.neg", product) if negative else product


def _signed_magnitudes(a, b, operation):
    def right(x, a_negative):
        return _int_cases(
            _INT,
            lambda y: operation(a_negative, x, y),
            lambda y: operation(not a_negative, x, _app("Magnitude.succ", y)),
            b,
        )

    return _int_cases(
        _INT, lambda x: right(x, False),
        lambda x: right(_app("Magnitude.succ", x), True),
        a,
    )


_DIV_RESULT = _global("Magnitude.divResult")


def _div_result(quotient, remainder):
    return _app("Magnitude.divPair", quotient, remainder)


def _div_split(result, build, value):
    return _app(
        "Magnitude.divResult.rec0", _lambda(_DIV_RESULT, lambda _: result),
        _lambda(_MAGNITUDE, lambda q: _lambda(_MAGNITUDE, lambda r: build(q, r))),
        value,
    )


def _try_subtract(denominator, previous):
    def advance(digit, remainder):
        return _int_cases(
            _DIV_RESULT,
            lambda remaining: _div_result(_app("Magnitude.succ", digit), remaining),
            lambda _: _div_result(digit, remainder),
            _app("Int.difference", remainder, denominator),
        )

    return _div_split(_DIV_RESULT, advance, previous)


def _division_digit(denominator, low, previous):
    def next_digit(high, remainder):
        chunk = _app("Magnitude.joinDigit", low, remainder)
        state = _div_result(_magnitude_literal(0), chunk)
        # A base-8 quotient digit requires at most seven subtractions.
        for _ in range(7):
            state = _app("Magnitude.trySubtract", denominator, state)
        return _div_split(
            _DIV_RESULT,
            lambda digit, rest: _div_result(
                _app("Magnitude.joinDigit", _app("Magnitude.low", digit), high), rest,
            ),
            state,
        )

    return _div_split(_DIV_RESULT, next_digit, previous)


def _division(numerator, denominator):
    initial = _div_result(_magnitude_literal(0), _magnitude_literal(0))
    return _magnitude_cases(
        _DIV_RESULT, initial,
        lambda p: _positive_induct(
            lambda _: _DIV_RESULT,
            [_app("Magnitude.divDigit", denominator, _digit(n), initial) for n in range(1, 8)],
            lambda low, high, ih: _app("Magnitude.divDigit", denominator, low, ih), p,
        ),
        numerator,
    )


def _floor_with_magnitudes(negative, numerator, denominator):
    def positive_denominator(_):
        def signed_result(quotient, remainder):
            if not negative:
                return _app("Int.nonneg", quotient)
            # -q for an exact division; -q-1 when there is a remainder.
            return _magnitude_cases(
                _INT, _app("Int.neg", _app("Int.nonneg", quotient)),
                lambda _: _app("Int.negSucc", quotient), remainder,
            )

        return _div_split(
            _INT, signed_result, _app("Magnitude.divide", numerator, denominator),
        )

    return _magnitude_cases(_INT, _int_literal(0), positive_denominator, denominator)


def _multiply_int(a, b):
    default = _app("Int.mulGeneral", a, b)

    return _int_cases(
        _INT,
        lambda n: _magnitude_cases(
            _INT, _int_literal(0),
            lambda p: _positive_induct(
                lambda _: _INT, [a, *([default] * 6)],
                lambda low, high, ih: default, p,
            ),
            n,
        ),
        lambda _: default, b,
    )


def _compact_product_declarations():
    return [
        _curried_definition("Magnitude.scaleDigit", (_DIGIT, _MAGNITUDE), _MAGNITUDE, _scale_digit),
        _curried_definition("Magnitude.mul", (_MAGNITUDE, _MAGNITUDE), _MAGNITUDE, _mul_magnitude),
        _curried_definition(
            "Int.mulGeneral", (_INT, _INT), _INT,
            lambda a, b: _signed_magnitudes(a, b, _multiply_with_magnitudes),
        ),
        _curried_definition("Int.mul", (_INT, _INT), _INT, _multiply_int),
        _inductive("Magnitude.divResult", [
            ("Magnitude.divPair", (_MAGNITUDE, _MAGNITUDE), ()),
        ]),
        _curried_definition(
            "Magnitude.low", (_MAGNITUDE,), _DIGIT,
            lambda n: _magnitude_cases(_DIGIT, _digit(0), lambda p: _app("Positive.low", p), n),
        ),
        _curried_definition(
            "Magnitude.trySubtract", (_MAGNITUDE, _DIV_RESULT), _DIV_RESULT, _try_subtract,
        ),
        _curried_definition(
            "Magnitude.divDigit", (_MAGNITUDE, _DIGIT, _DIV_RESULT), _DIV_RESULT, _division_digit,
        ),
        _curried_definition("Magnitude.divide", (_MAGNITUDE, _MAGNITUDE), _DIV_RESULT, _division),
        _curried_definition(
            "Int.div", (_INT, _INT), _INT,
            lambda a, b: _signed_magnitudes(a, b, _floor_with_magnitudes),
        ),
    ]


def _integer_declarations():
    return (
        _compact_declarations() + _compact_step_declarations()
        + _compact_add_declarations() + _compact_product_declarations()
    )
