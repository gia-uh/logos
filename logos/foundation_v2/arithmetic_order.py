"""Compact integer comparison and checked introduction rules."""

from .arithmetic import (
    _app, _global, _inductive, _lambda, _pi, _theorem, _universe,
)
from .arithmetic_compact import (
    _DIGIT, _INT, _MAGNITUDE, _POSITIVE, _curried_definition, _digit,
    _digit_pair_table, _int_cases, _int_literal, _magnitude_cases,
    _magnitude_literal, _positive, _positive_induct,
)

_UNIT = _global("Order.unit")
_TT = _global("Order.tt")
_EMPTY = _global("Order.empty")
_CMP = _global("Order.comparison")
_LT = _global("Order.less")
_EQ = _global("Order.equal")
_GT = _global("Order.greater")
_U0 = _universe()


def _ordering_cases(result, less, equal, greater, value, *, sort=0):
    return _app(
        f"Order.comparison.rec{sort}", _lambda(_CMP, lambda _: result),
        less, equal, greater, value,
    )


def _absurd(result, proof):
    return _app("Order.empty.rec0", _lambda(_EMPTY, lambda _: result), proof)


def _compare_digits(a, b):
    return _digit_pair_table(_CMP, a, b, lambda x, y: _LT if x < y else _GT if x > y else _EQ)


def _lexicographic(high, low):
    return _ordering_cases(_CMP, _LT, low, _GT, high)


def _compare_positive(a, b):
    def compare_low(low, high_comparison, right):
        return _app("Order.lex", high_comparison, _app("Digit.compare", low, _app("Positive.low", right)))

    return _app(_positive_induct(
        lambda _: _pi(_POSITIVE, lambda _: _CMP),
        [
            _lambda(_POSITIVE, lambda p: compare_low(
                _digit(n), _magnitude_cases(_CMP, _EQ, lambda _: _LT, _app("Positive.high", p)), p,
            ))
            for n in range(1, 8)
        ],
        lambda low, high, previous: _lambda(
            _POSITIVE, lambda p: compare_low(
                low,
                _magnitude_cases(
                    _CMP, _GT, lambda upper: _app(previous, upper), _app("Positive.high", p),
                ),
                p,
            ),
        ),
        a,
    ), b)


def _compare_magnitude(a, b):
    return _magnitude_cases(
        _CMP, _magnitude_cases(_CMP, _EQ, lambda _: _LT, b),
        lambda x: _magnitude_cases(_CMP, _GT, lambda y: _app("Positive.compare", x, y), b),
        a,
    )


def _int_order(a, b, *, strict):
    def compare(x, y):
        return _ordering_cases(
            _U0, _UNIT, _EMPTY if strict else _UNIT, _EMPTY,
            _app("Magnitude.compare", x, y), sort=1,
        )

    return _app(
        "Int.rec1", _lambda(_INT, lambda _: _U0),
        _lambda(_MAGNITUDE, lambda x: _app(
            "Int.rec1", _lambda(_INT, lambda _: _U0),
            _lambda(_MAGNITUDE, lambda y: compare(x, y)), _lambda(_MAGNITUDE, lambda _: _EMPTY), b,
        )),
        _lambda(_MAGNITUDE, lambda x: _app(
            "Int.rec1", _lambda(_INT, lambda _: _U0),
            _lambda(_MAGNITUDE, lambda _: _UNIT), _lambda(_MAGNITUDE, lambda y: compare(y, x)), b,
        )),
        a,
    )


def _int_le(a, b):
    return _app("Int.le", a, b)


def _int_lt(a, b):
    return _app("Int.lt", a, b)


def _accept_le(comparison):
    return _ordering_cases(_U0, _UNIT, _UNIT, _EMPTY, comparison, sort=1)


def _accept_lt(comparison):
    return _ordering_cases(_U0, _UNIT, _EMPTY, _EMPTY, comparison, sort=1)


def _lex_le():
    def claim(high):
        return _pi(_CMP, lambda low: _pi(
            _accept_le(high), lambda _: _pi(
                _accept_le(low), lambda _: _accept_le(_app("Order.lex", high, low)),
            ),
        ))

    return _theorem(
        "Order.lexLe", _pi(_CMP, claim),
        _lambda(_CMP, lambda high: _app(
            "Order.comparison.rec0", _lambda(_CMP, claim),
            _lambda(_CMP, lambda low: _lambda(_UNIT, lambda _: _lambda(_accept_le(low), lambda _: _TT))),
            _lambda(_CMP, lambda low: _lambda(_UNIT, lambda _: _lambda(_accept_le(low), lambda proof: proof))),
            _lambda(_CMP, lambda low: _lambda(_EMPTY, lambda bad: _lambda(_accept_le(low), lambda _: bad))),
            high,
        )),
    )


def _le_refl_digit():
    def claim(digit):
        return _accept_le(_app("Digit.compare", digit, digit))

    return _theorem(
        "Digit.leRefl", _pi(_DIGIT, claim),
        _lambda(_DIGIT, lambda d: _app("Digit.rec0", _lambda(_DIGIT, claim), *([_TT] * 8), d)),
    )


def _le_refl_positive():
    def claim(p):
        return _accept_le(_app("Positive.compare", p, p))

    def step(low, high, ih):
        return _app(
            "Order.lexLe", _app("Positive.compare", high, high),
            _app("Digit.compare", low, low), ih, _app("Digit.leRefl", low),
        )

    return _theorem(
        "Positive.leRefl", _pi(_POSITIVE, claim),
        _lambda(_POSITIVE, lambda p: _positive_induct(claim, [_TT] * 7, step, p)),
    )


def _le_refl_magnitude():
    def claim(m):
        return _accept_le(_app("Magnitude.compare", m, m))

    return _theorem(
        "Magnitude.leRefl", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _TT,
            _lambda(_POSITIVE, lambda p: _app("Positive.leRefl", p)), m,
        )),
    )


def _le_refl():
    return _theorem(
        "le_refl", _pi(_INT, lambda a: _int_le(a, a)),
        _lambda(_INT, lambda a: _app(
            "Int.rec0", _lambda(_INT, lambda x: _int_le(x, x)),
            _lambda(_MAGNITUDE, lambda n: _app("Magnitude.leRefl", n)),
            _lambda(_MAGNITUDE, lambda n: _app("Magnitude.leRefl", n)), a,
        )),
    )


def _zero_le_nonnegative():
    def claim(m):
        return _int_le(_int_literal(0), _app("Int.nonneg", m))

    return _theorem(
        "Int.zeroLeNonnegative", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _TT,
            _lambda(_POSITIVE, lambda _: _TT), m,
        )),
    )


def _order_declarations():
    return [
        _inductive("Order.unit", [("Order.tt", (), ())]),
        _inductive("Order.empty", []),
        _inductive("Order.comparison", [
            ("Order.less", (), ()), ("Order.equal", (), ()), ("Order.greater", (), ()),
        ], eliminators=(0, 1)),
        _curried_definition("Order.lex", (_CMP, _CMP), _CMP, _lexicographic),
        _curried_definition("Digit.compare", (_DIGIT, _DIGIT), _CMP, _compare_digits),
        _curried_definition("Positive.compare", (_POSITIVE, _POSITIVE), _CMP, _compare_positive),
        _curried_definition("Magnitude.compare", (_MAGNITUDE, _MAGNITUDE), _CMP, _compare_magnitude),
        _curried_definition("Int.le", (_INT, _INT), _U0, lambda a, b: _int_order(a, b, strict=False)),
        _curried_definition("Int.lt", (_INT, _INT), _U0, lambda a, b: _int_order(a, b, strict=True)),
        _lex_le(),
        _le_refl_digit(),
        _le_refl_positive(),
        _le_refl_magnitude(),
        _le_refl(),
        _zero_le_nonnegative(),
    ]
