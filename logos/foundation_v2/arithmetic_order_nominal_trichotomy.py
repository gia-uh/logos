"""Trichotomy proofs over the isolated nominal order provider."""

from .arithmetic import _INT, _app, _arrow, _lambda, _pi, _theorem
from .arithmetic_compact import _MAGNITUDE, _int_literal, _magnitude_literal
from .arithmetic_induction import _eq, _refl, _transport
from .arithmetic_order_nominal import _lt, _next
from .arithmetic_order_nominal_zero import _pos, _succ

_OR = "logic.Or.0.0"
_ZERO = _int_literal(0)


def _or(a, b):
    return _app(_OR, a, b)


def _left(a, b, term):
    return _app(_OR + ".left", a, b, term)


def _right(a, b, term):
    return _app(_OR + ".right", a, b, term)


def _cases(a, b, result, left, right, proof):
    return _app(
        _OR + ".elim.0", a, b, _lambda(_or(a, b), lambda _: result),
        _lambda(a, left), _lambda(b, right), proof,
    )


def _trichotomy(a, b):
    return _or(_lt(a, b), _or(_eq(_INT, a, b), _lt(b, a)))


def _less(a, b, proof):
    return _left(_lt(a, b), _or(_eq(_INT, a, b), _lt(b, a)), proof)


def _equal(a, b, proof):
    eq, gt = _eq(_INT, a, b), _lt(b, a)
    return _right(_lt(a, b), _or(eq, gt), _left(eq, gt, proof))


def _greater(a, b, proof):
    eq, gt = _eq(_INT, a, b), _lt(b, a)
    return _right(_lt(a, b), _or(eq, gt), _right(eq, gt, proof))


def _shift_both():
    def goal(a, b):
        return _lt(_next(a), _next(b))

    return _theorem(
        "Int.lt.shiftBoth",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_lt(a, b), goal(a, b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(_lt(a, b), lambda evidence: _app(
            "Int.lt.rec0",
            _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(_lt(x, y), lambda _: goal(x, y)))),
            _lambda(_INT, lambda x: _app("Int.lt.next", _next(x))),
            _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
                _lt(_next(x), y), lambda _: _lambda(
                    goal(_next(x), y), lambda ih: _app("Int.lt.prepend", _next(x), _next(y), ih),
                ),
            ))),
            a, b, evidence,
        )))),
    )


def _shift_trichotomy():
    def proof(a, b, trichotomy):
        x, y = _next(a), _next(b)
        lt, eq, gt = _lt(a, b), _eq(_INT, a, b), _lt(b, a)
        result = _trichotomy(x, y)
        return _cases(
            lt, _or(eq, gt), result,
            lambda below: _less(x, y, _app("Int.lt.shiftBoth", a, b, below)),
            lambda remaining: _cases(
                eq, gt, result,
                lambda equal: _equal(x, y, _transport(
                    _INT, a, b, equal, lambda value: _eq(_INT, x, _next(value)), _refl(_INT, x),
                )),
                lambda above: _greater(x, y, _app("Int.lt.shiftBoth", b, a, above)),
                remaining,
            ),
            trichotomy,
        )

    return _theorem(
        "Int.shiftTrichotomy",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_trichotomy(a, b), _trichotomy(_next(a), _next(b))))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _trichotomy(a, b), lambda p: proof(a, b, p),
        ))),
    )


def _nonnegative_trichotomy():
    def claim(a, b):
        return _trichotomy(_pos(a), _pos(b))

    def after_zero(m):
        return _app("Int.zeroLtPositiveSucc", m)

    def generic_right(a, base, step):
        return _lambda(_MAGNITUDE, lambda b: _app(
            "Magnitude.induction", _lambda(_MAGNITUDE, lambda n: claim(a, n)), base,
            _lambda(_MAGNITUDE, lambda n: _lambda(claim(a, n), lambda _: step(n))),
            b,
        ))

    def start():
        return generic_right(
            _magnitude_literal(0), _equal(_ZERO, _ZERO, _refl(_INT, _ZERO)),
            lambda n: _less(_ZERO, _pos(_succ(n)), after_zero(n)),
        )

    def advance(a, ih):
        return generic_right(
            _succ(a), _greater(_pos(_succ(a)), _ZERO, after_zero(a)),
            lambda b: _app("Int.shiftTrichotomy", _pos(a), _pos(b), _app(ih, b)),
        )

    return _theorem(
        "Int.nonnegativeTrichotomy",
        _pi(_MAGNITUDE, lambda a: _pi(_MAGNITUDE, lambda b: claim(a, b))),
        _lambda(_MAGNITUDE, lambda a: _app(
            "Magnitude.induction", _lambda(_MAGNITUDE, lambda n: _pi(_MAGNITUDE, lambda b: claim(n, b))),
            start(),
            _lambda(_MAGNITUDE, lambda n: _lambda(
                _pi(_MAGNITUDE, lambda b: claim(n, b)), lambda ih: advance(n, ih),
            )),
            a,
        )),
    )


def _zero_lt_positive_succ():
    def claim(m):
        return _lt(_ZERO, _pos(_succ(m)))

    return _theorem(
        "Int.zeroLtPositiveSucc", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.induction", _lambda(_MAGNITUDE, claim), _app("Int.lt.next", _ZERO),
            _lambda(_MAGNITUDE, lambda n: _lambda(claim(n), lambda ih: _app(
                "Int.lt.raiseRight", _ZERO, _pos(_succ(n)), ih,
            ))), m,
        )),
    )



def _nominal_nonnegative_trichotomy_declarations():
    return [_shift_both(), _shift_trichotomy(), _zero_lt_positive_succ(), _nonnegative_trichotomy()]
