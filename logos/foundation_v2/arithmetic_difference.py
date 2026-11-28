"""Checked equations for compact integer difference."""

from .arithmetic import _INT, _app, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _DIGIT, _MAGNITUDE, _POSITIVE, _int_literal, _positive, _positive_induct,
)
from .arithmetic_induction import _eq, _refl, _transport

_ZERO = _int_literal(0)


def _subtract_same_digit():
    def claim(d):
        return _eq(_INT, _app("Int.subtractLow", d, d, _ZERO), _ZERO)

    return _theorem(
        "Int.subtractSameDigit", _pi(_DIGIT, claim),
        _lambda(_DIGIT, lambda d: _app(
            "Digit.rec0", _lambda(_DIGIT, claim), *[_refl(_INT, _ZERO) for _ in range(8)], d,
        )),
    )


def _positive_difference_self():
    def difference(p):
        return _app("Positive.difference", p, _positive(p))

    def claim(p):
        return _eq(_INT, difference(p), _ZERO)

    def more(low, high, ih):
        def combine(value):
            return _app("Int.subtractLow", low, low, value)

        tail = difference(high)
        return _transport(
            _INT, _ZERO, tail,
            _app("eq_symm", tail, _ZERO, ih),
            lambda value: _eq(_INT, combine(value), _ZERO),
            _app("Int.subtractSameDigit", low),
        )

    return _theorem(
        "Positive.differenceSelf", _pi(_POSITIVE, claim),
        _lambda(_POSITIVE, lambda p: _positive_induct(
            claim, [_refl(_INT, _ZERO) for _ in range(7)], more, p,
        )),
    )


def _difference_self():
    def claim(m):
        return _eq(_INT, _app("Int.difference", m, m), _ZERO)

    return _theorem(
        "Int.differenceSelf", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _refl(_INT, _ZERO),
            _lambda(_POSITIVE, lambda p: _app("Positive.differenceSelf", p)), m,
        )),
    )


def _difference_declarations():
    return [_subtract_same_digit(), _positive_difference_self(), _difference_self()]
