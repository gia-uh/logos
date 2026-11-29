"""Checked adjacency for the compact signed subtraction used by addition."""

from .arithmetic import _INT, _app, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _DIGIT, _MAGNITUDE, _POSITIVE, _digit, _int_literal, _positive, _positive_induct,
    _positive_literal,
)
from .arithmetic_induction import _eq, _refl, _transport


_ONE = _int_literal(1)
_ZERO = _int_literal(0)


def _adjacent_difference(p):
    return _app("Int.difference", _positive(_app("Positive.succ", p)), _positive(p))


def _positive_difference_next():
    def claim(p):
        return _eq(_INT, _adjacent_difference(p), _ONE)

    def branch(d, high, previous):
        result = _ONE if d == 7 else _ZERO
        if d == 7:
            difference = _adjacent_difference(high)
            equality = previous
        else:
            difference = _app("Int.difference", _positive(high), _positive(high))
            equality = _app("Int.differenceSelf", _positive(high))

        def at(tail):
            return _eq(_INT, _app("Int.subtractLow", _digit((d + 1) % 8), _digit(d), tail), _ONE)

        return _transport(
            _INT, result, difference, _app("eq_symm", difference, result, equality), at, _refl(_INT, _ONE),
        )

    def more(low, high, previous):
        return _app(
            "Digit.rec0", _lambda(_DIGIT, lambda d: claim(_app("Positive.more", d, high))),
            *[branch(d, high, previous) for d in range(8)], low,
        )

    return _theorem(
        "Positive.differenceNext", _pi(_POSITIVE, claim), _lambda(_POSITIVE, lambda p: _positive_induct(
            claim, [_refl(_INT, _ONE)] * 7, more, p,
        )),
    )


def _magnitude_difference_next():
    def claim(m):
        return _eq(_INT, _app("Int.difference", _app("Magnitude.succ", m), m), _ONE)

    return _theorem(
        "Int.differenceNext", _pi(_MAGNITUDE, claim), _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _refl(_INT, _ONE),
            _lambda(_POSITIVE, lambda p: _app("Positive.differenceNext", p)), m,
        )),
    )


def _inverse_law_declarations():
    return [_positive_difference_next(), _magnitude_difference_next()]
