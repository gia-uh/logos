"""Propositional equations for compact magnitude addition."""

from .arithmetic import _INT, _app, _arrow, _global, _inductive, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _ADD_GENERAL, _ADD_KIND, _ADD_ONE, _ADD_ZERO, _DIGIT, _MAGNITUDE, _POSITIVE,
    _curried_definition, _digit, _int_literal, _keep_left, _magnitude_literal, _positive,
    _positive_induct, _positive_literal,
)
from .arithmetic_induction import _eq, _refl, _transport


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
        _positive_add_zero_right(),
        _nonnegative_add_zero_left(),
        *_addend_view_declarations(),
        *_add_one_nonnegative_declarations(),
    ]


def _nonnegative_add_zero_left():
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


def _nonnegative(magnitude):
    return _app("Int.nonneg", magnitude)


def _nonnegative_addend(magnitude):
    return _app("Int.classifyAddend", _nonnegative(magnitude))


def _addend_view(magnitude, case):
    return _app("Int.nonnegativeAddendView", magnitude, case)


def _select_addition(case, left, right):
    binary = _arrow(_INT, _arrow(_INT, _INT))
    return _app(
        "Int.addCase.rec0", _lambda(_ADD_KIND, lambda _: binary),
        _keep_left(), _lambda(_INT, lambda i: _lambda(_INT, lambda _: _app("Int.succ", i))),
        _global("Int.addGeneral"), case, left, right,
    )


def _addend_view_declarations():
    zero, one = _magnitude_literal(0), _magnitude_literal(1)
    basis = _inductive("Int.nonnegativeAddendView", [
        ("Int.nonnegativeAddendView.zero", (), (zero, _ADD_ZERO)),
        ("Int.nonnegativeAddendView.one", (), (one, _ADD_ONE)),
        ("Int.nonnegativeAddendView.other", (_MAGNITUDE,), ({"tag": "var", "index": 0}, _ADD_GENERAL)),
    ], indices=(_MAGNITUDE, _ADD_KIND))

    def claim(m):
        return _addend_view(m, _nonnegative_addend(m))

    def other(m):
        return _app("Int.nonnegativeAddendView.other", m)

    def positive(p):
        return _positive_induct(
            lambda n: claim(_positive(n)),
            [_global("Int.nonnegativeAddendView.one"), *[other(_magnitude_literal(n)) for n in range(2, 8)]],
            lambda lo, hi, _: other(_positive(_app("Positive.more", lo, hi))),
            p,
        )

    witness = _theorem(
        "Int.classifyNonnegativeAddend", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _global("Int.nonnegativeAddendView.zero"),
            _lambda(_POSITIVE, positive), m,
        )),
    )
    return [basis, _curried_definition("Int.addWithCase", (_ADD_KIND, _INT, _INT), _INT, _select_addition), witness]


def _one_addition_case(m, case):
    return _eq(_INT, _nonnegative(_succ(m)), _app(
        "Int.addWithCase", case, _int_literal(1), _nonnegative(m),
    ))


def _prove_add_one_nonnegative(m):
    return _app(
        "Int.nonnegativeAddendView.rec0",
        _lambda(_MAGNITUDE, lambda n: _lambda(_ADD_KIND, lambda c: _lambda(
            _addend_view(n, c), lambda _: _one_addition_case(n, c),
        ))),
        _refl(_INT, _int_literal(1)), _refl(_INT, _int_literal(2)),
        _lambda(_MAGNITUDE, lambda n: _app("Int.addOneNonnegativeGeneral", n)),
        m, _nonnegative_addend(m), _app("Int.classifyNonnegativeAddend", m),
    )


def _add_one_nonnegative_declarations():
    def general(m):
        successor = _succ(m)
        total = _app("Positive.add", _positive_literal(1), m)
        return _transport(
            _MAGNITUDE, successor, total, _app("Positive.addOneLeft", m),
            lambda value: _eq(_INT, _nonnegative(successor), _nonnegative(value)),
            _refl(_INT, _nonnegative(successor)),
        )

    return [
        _theorem(
            "Int.addOneNonnegativeGeneral", _pi(_MAGNITUDE, lambda m: _one_addition_case(m, _ADD_GENERAL)),
            _lambda(_MAGNITUDE, general),
        ),
        _theorem(
            "Int.addOneNonnegative",
            _pi(_MAGNITUDE, lambda m: _eq(
                _INT, _nonnegative(_succ(m)), _app("Int.add", _int_literal(1), _nonnegative(m)),
            )),
            _lambda(_MAGNITUDE, _prove_add_one_nonnegative),
        ),
    ]


def _positive_add_zero_right():
    zero = _magnitude_literal(0)

    def claim(p):
        return _eq(_MAGNITUDE, _app("Positive.add", p, zero), _positive(p))

    return _theorem(
        "Positive.addZeroRight", _pi(_POSITIVE, claim),
        _lambda(_POSITIVE, lambda p: _positive_induct(
            claim, [_refl(_MAGNITUDE, _magnitude_literal(d)) for d in range(1, 8)],
            lambda low, high, _: _refl(_MAGNITUDE, _positive(_app("Positive.more", low, high))), p,
        )),
    )
