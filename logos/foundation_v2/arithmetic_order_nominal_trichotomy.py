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


def _map_trichotomy():
    function = _arrow(_INT, _INT)

    def monotone(f):
        return _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_lt(a, b), _lt(_app(f, a), _app(f, b)))))

    def proof(f, policy, a, b, trichotomy):
        x, y = _app(f, a), _app(f, b)
        lt, eq, gt = _lt(a, b), _eq(_INT, a, b), _lt(b, a)
        result = _trichotomy(x, y)
        return _cases(
            lt, _or(eq, gt), result,
            lambda below: _less(x, y, _app(policy, a, b, below)),
            lambda remaining: _cases(
                eq, gt, result,
                lambda equal: _equal(x, y, _transport(
                    _INT, a, b, equal, lambda value: _eq(_INT, x, _app(f, value)), _refl(_INT, x),
                )),
                lambda above: _greater(x, y, _app(policy, b, a, above)),
                remaining,
            ),
            trichotomy,
        )

    return _theorem(
        "Int.mapTrichotomy",
        _pi(function, lambda f: _arrow(monotone(f), _pi(_INT, lambda a: _pi(
            _INT, lambda b: _arrow(_trichotomy(a, b), _trichotomy(_app(f, a), _app(f, b))),
        )))),
        _lambda(function, lambda f: _lambda(monotone(f), lambda policy: _lambda(
            _INT, lambda a: _lambda(_INT, lambda b: _lambda(
                _trichotomy(a, b), lambda outcome: proof(f, policy, a, b, outcome),
            )),
        ))),
    )


def _shift_trichotomy():
    return _theorem(
        "Int.shiftTrichotomy",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_trichotomy(a, b), _trichotomy(_next(a), _next(b))))),
        _app("Int.mapTrichotomy", _app("Int.succ"), _app("Int.lt.shiftBoth")),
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


def _mixed_strict():
    from .arithmetic_order_nominal_zero import _neg

    def claim(a, b):
        return _lt(_neg(a), _pos(b))

    return _theorem(
        "Int.negLtNonneg",
        _pi(_MAGNITUDE, lambda a: _pi(_MAGNITUDE, lambda b: claim(a, b))),
        _lambda(_MAGNITUDE, lambda a: _lambda(_MAGNITUDE, lambda b: _app(
            "Magnitude.induction", _lambda(_MAGNITUDE, lambda n: claim(a, n)),
            _app("Int.negSuccLtZero", a),
            _lambda(_MAGNITUDE, lambda n: _lambda(
                claim(a, n), lambda ih: _app("Int.lt.raiseRight", _neg(a), _pos(n), ih),
            )),
            b,
        ))),
    )


def _nominal_trichotomy_declarations():
    return [
        _shift_both(), _map_trichotomy(), _shift_trichotomy(), _zero_lt_positive_succ(), _nonnegative_trichotomy(), _mixed_strict(),
        *_negative_step_declarations(), _reverse_strict(), _negative_trichotomy(), _signed_trichotomy(),
    ]


def _negative_offset(x):
    return _app("Int.negativeOffset", x)


def _negative_step_declarations():
    from .arithmetic_compact import _curried_definition, _int_cases
    from .arithmetic_order_nominal import _nonnegative
    from .arithmetic_order_nominal_zero import _neg

    def statement(x):
        return _lt(_negative_offset(_next(x)), _negative_offset(x))

    def for_magnitude(m):
        lo = _neg(_succ(m))
        a, b = _next(lo), _neg(m)
        return _transport(
            _INT, a, b, _app("Int.negSuccStep", m),
            lambda upper: _lt(lo, upper), _app("Int.lt.next", lo),
        )

    return [
        _curried_definition("Int.negativeOffset", (_INT,), _INT, lambda x: _int_cases(_INT, _neg, _neg, x)),
        _theorem(
            "Int.reverseNonnegativeStep",
            _pi(_INT, lambda i: _arrow(_nonnegative(i), statement(i))),
            _lambda(_INT, lambda i: _lambda(_nonnegative(i), lambda proof: _app(
                "Int.nonnegative.rec0",
                _lambda(_INT, lambda x: _lambda(_nonnegative(x), lambda _: statement(x))),
                _lambda(_MAGNITUDE, for_magnitude), i, proof,
            ))),
        ),
    ]


def _reverse_strict():
    from .arithmetic_order_nominal import _nonnegative

    def claim(a, b):
        return _arrow(_nonnegative(a), _lt(_negative_offset(b), _negative_offset(a)))

    def step(a, b, ih):
        return _lambda(_nonnegative(a), lambda above: _app(
            "lt_trans", _negative_offset(b), _negative_offset(_next(a)), _negative_offset(a),
            _app(ih, _app("Int.nonnegativeStep", a, above)),
            _app("Int.reverseNonnegativeStep", a, above),
        ))

    return _theorem(
        "Int.lt.reverseNonnegative",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_lt(a, b), claim(a, b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(_lt(a, b), lambda comparison: _app(
            "Int.lt.rec0",
            _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(_lt(x, y), lambda _: claim(x, y)))),
            _lambda(_INT, lambda x: _app("Int.reverseNonnegativeStep", x)),
            _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
                _lt(_next(x), y), lambda _: _lambda(claim(_next(x), y), lambda ih: step(x, y, ih)),
            ))),
            a, b, comparison,
        )))),
    )


def _negative_trichotomy():
    from .arithmetic_order_nominal import _nonneg_intro
    from .arithmetic_order_nominal_zero import _neg

    def compare(a, b):
        x, y = _pos(a), _pos(b)
        neg_a, neg_b = _neg(a), _neg(b)
        lt, eq, gt = _lt(x, y), _eq(_INT, x, y), _lt(y, x)
        result = _trichotomy(neg_a, neg_b)

        def equal(path):
            return _equal(neg_a, neg_b, _transport(
                _INT, x, y, path,
                lambda position: _eq(_INT, neg_a, _negative_offset(position)), _refl(_INT, neg_a),
            ))

        return _cases(
            lt, _or(eq, gt), result,
            lambda comparison: _greater(neg_a, neg_b, _app("Int.lt.reverseNonnegative", x, y, comparison, _nonneg_intro(a))),
            lambda remainder: _cases(
                eq, gt, result, equal,
                lambda comparison: _less(neg_a, neg_b, _app("Int.lt.reverseNonnegative", y, x, comparison, _nonneg_intro(b))),
                remainder,
            ),
            _app("Int.nonnegativeTrichotomy", a, b),
        )

    return _theorem(
        "Int.negativeTrichotomy",
        _pi(_MAGNITUDE, lambda a: _pi(_MAGNITUDE, lambda b: _trichotomy(_neg(a), _neg(b)))),
        _lambda(_MAGNITUDE, lambda a: _lambda(_MAGNITUDE, lambda b: compare(a, b))),
    )


def _signed_trichotomy():
    from .arithmetic_order_nominal_zero import _neg

    def mixed(negative, positive):
        return _app("Int.negLtNonneg", negative, positive)

    def method(a, is_positive):
        x = _pos(a) if is_positive else _neg(a)
        return _lambda(_INT, lambda b: _app(
            "Int.rec0", _lambda(_INT, lambda y: _trichotomy(x, y)),
            _lambda(_MAGNITUDE, lambda y: (
                _app("Int.nonnegativeTrichotomy", a, y) if is_positive
                else _less(x, _pos(y), mixed(a, y))
            )),
            _lambda(_MAGNITUDE, lambda y: (
                _greater(x, _neg(y), mixed(y, a)) if is_positive
                else _app("Int.negativeTrichotomy", a, y)
            )),
            b,
        ))

    return _theorem(
        "lt_trichotomy",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _trichotomy(a, b))),
        _lambda(_INT, lambda a: _app(
            "Int.rec0", _lambda(_INT, lambda x: _pi(_INT, lambda y: _trichotomy(x, y))),
            _lambda(_MAGNITUDE, lambda x: method(x, True)),
            _lambda(_MAGNITUDE, lambda x: method(x, False)), a,
        )),
    )



def _nominal_nonnegative_trichotomy_declarations():
    return [_shift_both(), _map_trichotomy(), _shift_trichotomy(), _zero_lt_positive_succ(), _nonnegative_trichotomy()]
