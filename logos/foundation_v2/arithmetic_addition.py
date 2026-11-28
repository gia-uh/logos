"""Propositional equations for compact magnitude addition."""

from .arithmetic import _app, _lambda, _pi, _theorem
from .arithmetic_compact import _DIGIT, _MAGNITUDE, _POSITIVE, _digit, _magnitude_literal, _positive, _positive_induct, _positive_literal
from .arithmetic_induction import _eq, _refl


def _add_low(a, b, high):
    return _app("Magnitude.addLow", a, b, high)


def _join(d, m):
    return _app("Magnitude.joinDigit", _digit(d), m)


def _succ(m):
    return _app("Magnitude.succ", m)


def _join_succ(d):
    def next_value(high):
        if d < 7:
            return _join(d + 1, high)
        return _join(0, _succ(high))

    def claim(high):
        return _eq(_MAGNITUDE, _succ(_join(d, high)), next_value(high))

    return _theorem(
        f"Magnitude.joinSucc{d}", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda high: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim),
            _refl(_MAGNITUDE, next_value(_magnitude_literal(0))),
            _lambda(_POSITIVE, lambda p: _refl(_MAGNITUDE, next_value(_positive(p)))),
            high,
        )),
    )


def _add_low_succ(d):
    def left(b, high):
        return _add_low(_digit((d + 1) % 8), b, _succ(high) if d == 7 else high)

    def claim(b, high):
        return _eq(_MAGNITUDE, _succ(_add_low(_digit(d), b, high)), left(b, high))

    def method(b, high):
        total = d + b
        return _app(f"Magnitude.joinSucc{total % 8}", _succ(high) if total >= 8 else high)

    return _theorem(
        f"Magnitude.addLowSucc{d}", _pi(_DIGIT, lambda b: _pi(_MAGNITUDE, lambda high: claim(b, high))),
        _lambda(_DIGIT, lambda b: _lambda(_MAGNITUDE, lambda high: _app(
            "Digit.rec0", _lambda(_DIGIT, lambda n: claim(n, high)),
            *[method(n, high) for n in range(8)], b,
        ))),
    )


def _add_one_left():
    one = _positive_literal(1)

    def claim(n):
        return _eq(_MAGNITUDE, _succ(n), _app("Positive.add", one, n))

    def proof(p):
        def more(low, high, _):
            return _app(
                "Digit.rec0",
                _lambda(_DIGIT, lambda d: claim(_positive(_app("Positive.more", d, high)))),
                *[_app(f"Magnitude.joinSucc{d}", _positive(high)) for d in range(8)],
                low,
            )

        return _positive_induct(
            lambda pos: claim(_positive(pos)),
            [_app(f"Magnitude.joinSucc{d}", _magnitude_literal(0)) for d in range(1, 8)],
            more, p,
        )

    return _theorem(
        "Positive.addOneLeft", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda n: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _refl(_MAGNITUDE, _positive(one)),
            _lambda(_POSITIVE, proof), n,
        )),
    )


def _addition_declarations():
    return [
        *[_join_succ(d) for d in range(8)],
        *[_add_low_succ(d) for d in range(8)],
        _add_one_left(),
        _nonnegative_add_zero_left(),
    ]


def _nonnegative_add_zero_left():
    from .arithmetic import _INT
    from .arithmetic_compact import _int_literal

    zero = _int_literal(0)

    def result(m):
        return _app("Int.nonneg", m)

    def claim(m):
        return _eq(_INT, _app("Int.add", zero, result(m)), result(m))

    def positive(p):
        return _positive_induct(
            lambda n: claim(_positive(n)),
            [_refl(_INT, _int_literal(d)) for d in range(1, 8)],
            lambda low, high, _: _refl(_INT, result(_positive(_app("Positive.more", low, high)))),
            p,
        )

    return _theorem(
        "Int.addZeroLeftNonnegative", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _refl(_INT, zero), _lambda(_POSITIVE, positive), m,
        )),
    )
