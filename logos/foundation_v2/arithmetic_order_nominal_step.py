"""Successor and discreteness laws for indexed signed order."""

from .arithmetic import _INT, _app, _arrow, _global, _lambda, _pi, _theorem
from .arithmetic_compact import _int_literal
from .arithmetic_induction import _transport
from .arithmetic_order_nominal import _le, _lt, _next
from .arithmetic_order_nominal_laws import _cases

_FALSE = _global("logic.False")
_ONE = _int_literal(1)


def _successor(a):
    return _app("Int.add", a, _ONE)


def _cut_left():
    def result(a, b):
        return _le(_next(a), b)

    def more(a, b, tail):
        return _lambda(result(_next(a), b), lambda _: _app(
            "Int.le.strict", _next(a), b, tail,
        ))

    return _theorem(
        "Int.lt.cutLeft",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_lt(a, b), result(a, b)))),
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


def _lt_succ_le():
    return _theorem(
        "lt_succ_le",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_lt(a, b), _le(_successor(a), b)))),
        _app("Int.lt.cutLeft"),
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


def _le_before_successor():
    from .arithmetic_induction import _eq, _refl

    def result(x, y):
        return _pi(_INT, lambda a: _arrow(_eq(_INT, _next(a), x), _lt(a, y)))

    def refl_case(x):
        return _lambda(_INT, lambda a: _lambda(
            _eq(_INT, _next(a), x), lambda same: _transport(
                _INT, _next(a), x, same, lambda y: _lt(a, y), _app("Int.lt.next", a),
            ),
        ))

    def strict_case(x, y, evidence):
        return _lambda(_INT, lambda a: _lambda(
            _eq(_INT, _next(a), x), lambda same: _app(
                "Int.lt.prepend", a, y, _transport(
                    _INT, x, _next(a), _app("eq_symm", _next(a), x, same),
                    lambda lower: _lt(lower, y), evidence,
                ),
            ),
        ))

    return _theorem(
        "Int.le.beforeSuccessor",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_le(_next(a), b), _lt(a, b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _le(_next(a), b), lambda evidence: _app(
                _cases(
                    "Int.le", _next(a), b, evidence, result,
                    _lambda(_INT, refl_case),
                    _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
                        _lt(x, y), lambda before: strict_case(x, y, before),
                    ))),
                ),
                a, _refl(_INT, _next(a)),
            ),
        ))),
    )


def _lower_upper_bound():
    def pred(b):
        return _app("Int.pred", b)

    def result(a, b):
        return _le(a, pred(b))

    def base(a):
        return _transport(
            _INT, a, pred(_next(a)), _app("eq_symm", pred(_next(a)), a, _app("Int.predSucc", a)),
            lambda upper: _le(a, upper), _app("Int.le.refl", a),
        )

    def step(a, b):
        return _lambda(_lt(_next(a), b), lambda _: _lambda(
            result(_next(a), b), lambda ih: _app(
                "Int.le.strict", a, pred(b), _app("Int.le.beforeSuccessor", a, pred(b), ih),
            ),
        ))

    return _theorem(
        "Int.lt.lowerUpper", _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_lt(a, b), result(a, b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _lt(a, b), lambda evidence: _cases(
                "Int.lt", a, b, evidence, result,
                _lambda(_INT, base), _lambda(_INT, lambda x: _lambda(_INT, lambda y: step(x, y))),
            ),
        ))),
    )


def _cut_right():
    def premise(a, b):
        return _lt(a, _next(b))

    return _theorem(
        "Int.lt.cutRight",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(premise(a, b), _le(a, b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            premise(a, b), lambda before: _transport(
                _INT, _app("Int.pred", _next(b)), b, _app("Int.predSucc", b),
                lambda upper: _le(a, upper), _app("Int.lt.lowerUpper", a, _next(b), before),
            ),
        ))),
    )


def _lt_add_one_le():
    return _theorem(
        "lt_add_one_le",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_lt(a, _successor(b)), _le(a, b)))),
        _app("Int.lt.cutRight"),
    )


def _unshift_both():
    def premise(a, b):
        return _lt(_next(a), _next(b))

    return _theorem(
        "Int.lt.unshiftBoth",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(premise(a, b), _lt(a, b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            premise(a, b), lambda evidence: _app(
                "Int.le.beforeSuccessor", a, b, _app("Int.lt.cutRight", _next(a), b, evidence),
            ),
        ))),
    )


def _le_lt_successor():
    def result(a, b):
        return _lt(a, _successor(b))

    return _theorem(
        "Int.le.ltSuccessor",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_le(a, b), result(a, b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _le(a, b), lambda evidence: _cases(
                "Int.le", a, b, evidence, result,
                _lambda(_INT, lambda x: _app("Int.lt.next", x)),
                _lambda(_INT, lambda x: _lambda(_INT, lambda y: _app("Int.lt.raiseRight", x, y))),
            ),
        ))),
    )


def _nominal_step_declarations():
    return [
        _cut_left(), _lt_succ_le(), _lt_succ_fwd(), _le_before_successor(), _lower_upper_bound(),
        _cut_right(), _lt_add_one_le(), _le_lt_successor(), _unshift_both(),
    ]
