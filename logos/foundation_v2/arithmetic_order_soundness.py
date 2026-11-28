"""Checked equations for the compact computational comparator."""

from .arithmetic import _INT, _app, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _DIGIT, _MAGNITUDE, _POSITIVE, _positive_induct,
)
from .arithmetic_induction import _eq, _refl, _transport
from .arithmetic_order import _CMP, _EQ


def _self_comparison(domain, type_name, proof):
    def claim(a):
        return _eq(_CMP, _EQ, _app(f"{type_name}.compare", a, a))

    return _theorem(
        f"{type_name}.compareSelf", _pi(domain, claim),
        _lambda(domain, lambda value: proof(value, claim)),
    )


def _digit_self(d, claim):
    return _app(
        "Digit.rec0", _lambda(_DIGIT, claim), *[_refl(_CMP, _EQ) for _ in range(8)], d,
    )


def _positive_self(value, claim):
    def step(low, high, ih):
        lower = _app("Digit.compare", low, low)
        upper = _app("Positive.compare", high, high)
        return _transport(
            _CMP, _EQ, upper, ih,
            lambda order: _eq(_CMP, _EQ, _app("Order.lex", order, lower)),
            _app("Digit.compareSelf", low),
        )

    return _positive_induct(claim, [_refl(_CMP, _EQ) for _ in range(7)], step, value)


def _magnitude_self(value, claim):
    return _app(
        "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _refl(_CMP, _EQ),
        _lambda(_POSITIVE, lambda p: _app("Positive.compareSelf", p)), value,
    )


def _int_self(value, claim):
    method = _lambda(_MAGNITUDE, lambda m: _app("Magnitude.compareSelf", m))
    return _app("Int.rec0", _lambda(_INT, claim), method, method, value)


def _comparison_equations():
    return [
        _self_comparison(_DIGIT, "Digit", _digit_self),
        _self_comparison(_POSITIVE, "Positive", _positive_self),
        _self_comparison(_MAGNITUDE, "Magnitude", _magnitude_self),
        _self_comparison(_INT, "Int", _int_self),
    ]


def _strict_inequality_declarations():
    from .arithmetic_order import _FALSE, _int_lt

    def not_equal(a, b):
        return _pi(_eq(_INT, a, b), lambda _: _FALSE)

    def claim(a, b):
        return _pi(_int_lt(a, b), lambda _: not_equal(a, b))

    def proof(a, b):
        return _lambda(_int_lt(a, b), lambda before: _lambda(
            _eq(_INT, a, b), lambda same: _app(
                _transport(
                    _INT, a, b, same, lambda x: _pi(_int_lt(a, x), lambda _: _FALSE),
                    _app("lt_irrefl", a),
                ),
                before,
            ),
        ))

    return [_theorem(
        "lt_neq", _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: proof(a, b))),
    )]
