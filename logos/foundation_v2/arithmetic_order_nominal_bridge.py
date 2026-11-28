"""Checked compatibility of nominal and computational comparisons at zero."""

from .arithmetic import _INT, _app, _arrow, _lambda, _pi, _required_declarations, _theorem
from .arithmetic_compact import _MAGNITUDE, _POSITIVE, _int_literal
from .arithmetic_order import _EMPTY, _TT, _absurd, _order_declarations
from .arithmetic_order_nominal import _le, _lt
from .arithmetic_order_nominal_zero import _from_false, _neg, _pos, _zero_le_nonnegative_evidence

_ZERO = _int_literal(0)


def _comparative_declarations():
    """Keep the former computational predicates under experimental bridge IDs."""
    names = {
        "Int.le": "Int.computationalLe",
        "Int.lt": "Int.computationalLt",
    }
    return [
        {**declaration, "id": names.get(declaration["id"], declaration["id"])}
        for declaration in _required_declarations(_order_declarations(), names)
    ]


def _computational_lt_zero(a):
    return _app("Int.computationalLt", a, _ZERO)


def _zero_computational_le(a):
    return _app("Int.computationalLe", _ZERO, a)


def _nominal_lt_zero(a):
    return _lt(a, _ZERO)


def _zero_nominal_le(a):
    return _le(_ZERO, a)


def _on_magnitude(m, motive, zero, successor):
    return _app(
        "Magnitude.rec0", _lambda(_MAGNITUDE, motive),
        zero, _lambda(_POSITIVE, successor), m,
    )


def _bridge(name, source, destination, on_nonnegative, on_negative):
    def motive(i):
        return _arrow(source(i), destination(i))

    return _theorem(
        name, _pi(_INT, motive),
        _lambda(_INT, lambda i: _app(
            "Int.rec0", _lambda(_INT, motive),
            _lambda(_MAGNITUDE, on_nonnegative), _lambda(_MAGNITUDE, on_negative), i,
        )),
    )


def _nominal_zero_bridge_declarations():
    def impossible_computational_lt(m):
        return _on_magnitude(
            m, lambda n: _arrow(_computational_lt_zero(_pos(n)), _nominal_lt_zero(_pos(n))),
            _lambda(_EMPTY, lambda p: _absurd(_nominal_lt_zero(_ZERO), p)),
            lambda p: _lambda(_EMPTY, lambda bad: _absurd(
                _nominal_lt_zero(_pos(_app("Magnitude.positive", p))), bad,
            )),
        )

    def impossible_nominal_lt(m):
        return _lambda(_nominal_lt_zero(_pos(m)), lambda witness: _from_false(
            _computational_lt_zero(_pos(m)), _app("Int.noPositiveLtZero", m, witness),
        ))

    def computational_le(m):
        return _lambda(_zero_nominal_le(_pos(m)), lambda _: _on_magnitude(
            m, lambda n: _zero_computational_le(_pos(n)), _TT, lambda _: _TT,
        ))

    def impossible_nominal_le(m):
        return _lambda(_zero_nominal_le(_neg(m)), lambda witness: _from_false(
            _zero_computational_le(_neg(m)), _app(
                "Int.noNegativeNonnegative", m, _zero_le_nonnegative_evidence(_neg(m), witness),
            ),
        ))

    return [
        *_comparative_declarations(),
        _bridge(
            "Int.lt.fromComputationalZero", _computational_lt_zero, _nominal_lt_zero,
            impossible_computational_lt,
            lambda m: _lambda(_computational_lt_zero(_neg(m)), lambda _: _app("Int.negSuccLtZero", m)),
        ),
        _bridge(
            "Int.lt.toComputationalZero", _nominal_lt_zero, _computational_lt_zero,
            impossible_nominal_lt,
            lambda m: _lambda(_nominal_lt_zero(_neg(m)), lambda _: _TT),
        ),
        _bridge(
            "Int.le.fromComputationalZero", _zero_computational_le, _zero_nominal_le,
            lambda m: _lambda(_zero_computational_le(_pos(m)), lambda _: _app("Int.zeroLeNonnegative", m)),
            lambda m: _lambda(_EMPTY, lambda p: _absurd(_zero_nominal_le(_neg(m)), p)),
        ),
        _bridge(
            "Int.le.toComputationalZero", _zero_nominal_le, _zero_computational_le,
            computational_le, impossible_nominal_le,
        ),
    ]
