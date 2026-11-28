"""Checked order laws used at the zero bound."""

from .arithmetic import _app, _arrow, _lambda, _pi, _theorem
from .arithmetic_compact import _INT, _MAGNITUDE, _int_literal
from .arithmetic_order import _EMPTY, _FALSE, _TT, _UNIT, _absurd, _int_le, _int_lt, _not


def _zero_cases(identifier, claim, nonnegative, negative):

    def from_nonnegative(n):
        return nonnegative(_app("Int.nonneg", n), n)

    return _theorem(
        identifier, _pi(_INT, claim),
        _lambda(_INT, lambda n: _app(
            "Int.rec0", _lambda(_INT, claim),
            _lambda(_MAGNITUDE, from_nonnegative), _lambda(_MAGNITUDE, negative), n,
        )),
    )


def _not_lt_zero_le():
    zero = _int_literal(0)

    return _zero_cases(
        "not_lt_zero_le", lambda i: _arrow(_not(_int_lt(i, zero)), _int_le(zero, i)),
        lambda i, m: _lambda(_not(_int_lt(i, zero)), lambda _: _app("Int.zeroLeNonnegative", m)),
        lambda _: _lambda(_not(_UNIT), lambda disproves: _app(
            "logic.False.elim.0", _lambda(_FALSE, lambda _: _EMPTY), _app(disproves, _TT),
        )),
    )


def _magnitude_not_lt_zero():
    from .arithmetic_order import _accept_lt
    from .arithmetic_compact import _POSITIVE, _magnitude_literal

    def claim(m):
        return _not(_accept_lt(_app("Magnitude.compare", m, _magnitude_literal(0))))

    refute = _lambda(_EMPTY, lambda bad: _absurd(_FALSE, bad))
    return _theorem(
        "Magnitude.notLtZero", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda n: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim),
            refute, _lambda(_POSITIVE, lambda _: refute), n,
        )),
    )


def _zero_le_not_lt():
    zero = _int_literal(0)

    return _zero_cases(
        "zero_le_not_lt", lambda i: _arrow(_int_le(zero, i), _not(_int_lt(i, zero))),
        lambda i, m: _lambda(_int_le(zero, i), lambda _: _app("Magnitude.notLtZero", m)),
        lambda _: _lambda(_EMPTY, lambda bad: _absurd(_not(_UNIT), bad)),
    )


def _zero_le_add_one():
    zero = _int_literal(0)
    one = _int_literal(1)

    def claim(i):
        return _arrow(_int_le(zero, i), _int_le(zero, _app("Int.add", i, one)))

    return _zero_cases(
        "zero_le_add_one", claim,
        lambda i, m: _lambda(_int_le(zero, i), lambda _: _app(
            "Int.zeroLeNonnegative", _app("Magnitude.succ", m),
        )),
        lambda n: _lambda(_EMPTY, lambda bad: _absurd(
            _int_le(zero, _app("Int.add", _app("Int.negSucc", n), one)), bad,
        )),
    )


def _zero_order_declarations():
    """Requires logic.False with elim.0 from the shared Prelude."""
    return [_not_lt_zero_le(), _magnitude_not_lt_zero(), _zero_le_not_lt(), _zero_le_add_one()]
