"""Successor and discreteness laws for indexed signed order."""

from .arithmetic import _INT, _app, _arrow, _global, _lambda, _pi, _theorem
from .arithmetic_compact import _int_literal
from .arithmetic_order_nominal import _le, _lt, _next
from .arithmetic_order_nominal_laws import _cases

_FALSE = _global("logic.False")
_ONE = _int_literal(1)


def _successor(a):
    return _app("Int.add", a, _ONE)


def _lt_succ_le():
    def result(a, b):
        return _le(_next(a), b)

    def more(a, b, tail):
        return _lambda(result(_next(a), b), lambda _: _app(
            "Int.le.strict", _next(a), b, tail,
        ))

    return _theorem(
        "lt_succ_le",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_lt(a, b), _le(_successor(a), b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _lt(a, b), lambda evidence: _cases(
                "Int.lt", a, b, evidence, result,
                _lambda(_INT, lambda x: _app("Int.le.refl", _next(x))),
                _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
                    _lt(_next(x), y), lambda tail: more(x, y, tail),
                ))),
            ),
        ))),
    )


def _lt_succ_fwd():
    def premise(a, b):
        return _lt(a, _successor(b))

    return _theorem(
        "lt_succ_fwd",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(
            premise(a, b), _arrow(_lt(b, a), _FALSE),
        ))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            premise(a, b), lambda before: _lambda(
                _lt(b, a), lambda after: _app(
                    "lt_irrefl", a,
                    _app("lt_le_trans", a, _successor(b), a, before, _app("lt_succ_le", b, a, after)),
                ),
            ),
        ))),
    )


def _nominal_step_declarations():
    return [_lt_succ_le(), _lt_succ_fwd()]
