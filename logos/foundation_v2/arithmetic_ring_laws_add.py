"""Commutativity of signed integer addition (legacy row 1, ``add_comm``).

``Int.add`` dispatches on its right operand: it returns the left operand at
zero, its successor at one, and ``Int.addGeneral`` otherwise.  This module
proves that the dispatch agrees with ``Int.addGeneral`` everywhere, so the
already checked commutativity of ``Int.addGeneral`` transports to ``Int.add``.
"""

from .arithmetic import _INT, _app, _global, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _DIGIT, _MAGNITUDE, _POSITIVE, _digit, _int_literal, _magnitude_literal,
    _positive, _positive_induct, _positive_literal,
)
from .arithmetic_induction import _eq, _refl, _transport


_ZERO = _int_literal(0)
_ONE = _int_literal(1)


def _trans(a, b, c, first, second):
    """Compose ``a = b`` and ``b = c``."""
    return _transport(_INT, b, c, second, lambda value: _eq(_INT, a, value), first)


def _succ(value):
    return _app("Int.succ", value)


def _pred(value):
    return _app("Int.pred", value)


def _negsucc(value):
    return _app("Int.negSucc", value)


def _join(d, value):
    return _app("Magnitude.joinDigit", _digit(d), value)


def _mag_succ(value):
    return _app("Magnitude.succ", value)


def _pred_neg_nonnegative():
    """``Int.pred (Int.neg (Int.nonneg m)) = Int.negSucc m``."""
    neg = _global("Int.neg")
    pred = _global("Int.pred")
    nonneg = _global("Int.nonneg")
    negsucc = _global("Int.negSucc")

    def claim(m):
        return _eq(_INT, _app(pred, _app(neg, _app(nonneg, m))), _app(negsucc, m))

    def positive(p):
        before = _app("Magnitude.succ", _app("Positive.pred", p))
        after = _positive(p)
        return _transport(
            _MAGNITUDE, before, after, _app("Positive.succPred", p),
            lambda n: _eq(_INT, _app(negsucc, before), _app(negsucc, n)),
            _refl(_INT, _app(negsucc, before)),
        )

    return _theorem(
        "Int.predNegNonnegative", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim),
            _refl(_INT, _app(negsucc, _magnitude_literal(0))),
            _lambda(_POSITIVE, positive), m,
        )),
    )


def _add_general_zero_left():
    """``Int.addGeneral 0 a = a``.

    The nonnegative case is definitional: ``Magnitude.add`` returns its right
    operand at zero.  The negative case is the checked predecessor identity.
    """
    add = _global("Int.addGeneral")
    nonneg = _global("Int.nonneg")

    def claim(a):
        return _eq(_INT, _app(add, _ZERO, a), a)

    def nonnegative(m):
        return _refl(_INT, _app(nonneg, m))

    def negative(m):
        return _app("Int.predNegNonnegative", m)

    return _theorem(
        "Int.addGeneralZeroLeft", _pi(_INT, claim),
        _lambda(_INT, lambda a: _app(
            "Int.rec0", _lambda(_INT, claim),
            _lambda(_MAGNITUDE, nonnegative), _lambda(_MAGNITUDE, negative), a,
        )),
    )


def _zero_right_term(a):
    add = _global("Int.addGeneral")
    return _trans(
        _app(add, a, _ZERO), _app(add, _ZERO, a), a,
        _app("Int.addGeneralComm", a, _ZERO), _app("Int.addGeneralZeroLeft", a),
    )


def _add_general_zero_right():
    """``Int.addGeneral a 0 = a`` from commutativity and the left identity."""
    add = _global("Int.addGeneral")

    def claim(a):
        return _eq(_INT, _app(add, a, _ZERO), a)

    return _theorem(
        "Int.addGeneralZeroRight", _pi(_INT, claim),
        _lambda(_INT, lambda a: _zero_right_term(a)),
    )


def _carry_rewrite():
    """Share the ``succ (pred high) = positive high`` rewrite across carry digits.

    ``pred (1 - positive (more d high))`` normalizes, for ``d >= 2``, to
    ``negSucc (succ (join (d-2) (succ (pred high))))``.  Transporting
    ``Positive.succPred high`` once here, with the digit abstract, lets every
    carry branch apply one checked theorem instead of building its own transport.
    """
    def join(d, value):
        return _app("Magnitude.joinDigit", d, value)

    def left(d, high):
        return _negsucc(_mag_succ(join(d, _mag_succ(_app("Positive.pred", high)))))

    def claim(d, high):
        return _eq(_INT, left(d, high), _negsucc(_mag_succ(join(d, _positive(high)))))

    def proof(d, high):
        succ_pred = _mag_succ(_app("Positive.pred", high))
        return _transport(
            _MAGNITUDE, succ_pred, _positive(high), _app("Positive.succPred", high),
            lambda n: _eq(_INT, left(d, high), _negsucc(_mag_succ(join(d, n)))),
            _refl(_INT, left(d, high)),
        )

    return _theorem(
        "Int.carryRewrite",
        _pi(_DIGIT, lambda d: _pi(_POSITIVE, lambda high: claim(d, high))),
        _lambda(_DIGIT, lambda d: _lambda(_POSITIVE, lambda high: proof(d, high))),
    )


def _pred_one_difference_step(d, high):
    """``pred (1 - positive (more d high)) = succ (negSucc (positive (more d high)))``."""
    pred_high = _app("Positive.pred", high)
    succ_pred = _mag_succ(pred_high)
    if d == 0:
        before = _mag_succ(_join(6, pred_high))
        after = _join(7, pred_high)
        return _transport(
            _MAGNITUDE, before, after, _app("Magnitude.joinSucc6", pred_high),
            lambda n: _eq(_INT, _negsucc(before), _negsucc(n)),
            _refl(_INT, _negsucc(before)),
        )
    if d == 1:
        before = _mag_succ(_join(7, pred_high))
        middle = _join(0, succ_pred)
        after = _join(0, _positive(high))
        first = _transport(
            _MAGNITUDE, before, middle, _app("Magnitude.joinSucc7", pred_high),
            lambda n: _eq(_INT, _negsucc(before), _negsucc(n)),
            _refl(_INT, _negsucc(before)),
        )
        second = _transport(
            _MAGNITUDE, succ_pred, _positive(high), _app("Positive.succPred", high),
            lambda n: _eq(_INT, _negsucc(middle), _negsucc(_join(0, n))),
            _refl(_INT, _negsucc(middle)),
        )
        return _trans(_negsucc(before), _negsucc(middle), _negsucc(after), first, second)
    low = d - 2
    return _app("Int.carryRewrite", _digit(low), high)


def _pred_one_difference():
    """``Int.pred (Int.difference 1 m) = Int.succ (Int.negSucc m)``."""
    one = _magnitude_literal(1)

    def difference(m):
        return _app("Int.difference", one, m)

    def claim(m):
        return _eq(_INT, _pred(difference(m)), _succ(_negsucc(m)))

    def last(d):
        return _refl(_INT, _succ(_negsucc(_positive(_positive_literal(d)))))

    def more(low, high, _ih):
        return _app(
            "Digit.rec0",
            _lambda(_DIGIT, lambda d: claim(_positive(_app("Positive.more", d, high)))),
            *[_pred_one_difference_step(d, high) for d in range(8)],
            low,
        )

    def positive(p):
        return _positive_induct(
            lambda n: claim(_positive(n)),
            [last(d) for d in range(1, 8)],
            more, p,
        )

    return _theorem(
        "Int.predOneDifference", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim),
            _refl(_INT, _ZERO),
            _lambda(_POSITIVE, positive), m,
        )),
    )


def _one_right_term(a):
    add = _global("Int.addGeneral")
    nonneg = _global("Int.nonneg")
    one = _ONE

    def nonnegative(m):
        left = _app(nonneg, m)
        first = _app("Int.addGeneralComm", left, one)
        second = _app(
            "eq_symm", _app(nonneg, _mag_succ(m)),
            _app("Int.addWithCase", _global("Int.addOther"), one, left),
            _app("Int.addOneNonnegativeGeneral", m),
        )
        return _trans(_app(add, left, one), _app(add, one, left), _succ(left), first, second)

    def negative(m):
        return _app("Int.predOneDifference", m)

    return _app(
        "Int.rec0", _lambda(_INT, lambda i: _eq(_INT, _app(add, i, one), _succ(i))),
        _lambda(_MAGNITUDE, nonnegative), _lambda(_MAGNITUDE, negative), a,
    )


def _add_general_one_right():
    """``Int.addGeneral a 1 = Int.succ a``."""
    add = _global("Int.addGeneral")
    one = _ONE

    def claim(a):
        return _eq(_INT, _app(add, a, one), _succ(a))

    return _theorem(
        "Int.addGeneralOneRight", _pi(_INT, claim),
        _lambda(_INT, lambda a: _one_right_term(a)),
    )


def _equation_term(a, b):
    add = _global("Int.add")
    general = _global("Int.addGeneral")
    nonneg = _global("Int.nonneg")
    one = _ONE

    def claim(value):
        return _eq(_INT, _app(add, a, value), _app(general, a, value))

    def zero():
        return _trans(
            _app(add, a, _ZERO), a, _app(general, a, _ZERO),
            _app("add_zero", a),
            _app("eq_symm", _app(general, a, _ZERO), a, _app("Int.addGeneralZeroRight", a)),
        )

    def one_case():
        return _trans(
            _app(add, a, one), _succ(a), _app(general, a, one),
            _refl(_INT, _succ(a)),
            _app("eq_symm", _app(general, a, one), _succ(a), _app("Int.addGeneralOneRight", a)),
        )

    def nonnegative(m):
        def last(d):
            if d == 1:
                return one_case()
            value = _app(nonneg, _positive(_positive_literal(d)))
            return _refl(_INT, _app(general, a, value))

        def more(low, high, _ih):
            value = _app(nonneg, _positive(_app("Positive.more", low, high)))
            return _refl(_INT, _app(general, a, value))

        def positive(p):
            return _positive_induct(
                lambda q: claim(_app(nonneg, _positive(q))),
                [last(d) for d in range(1, 8)], more, p,
            )

        return _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, lambda n: claim(_app(nonneg, n))),
            zero(), _lambda(_POSITIVE, positive), m,
        )

    def negative(m):
        value = _app("Int.negSucc", m)
        return _refl(_INT, _app(general, a, value))

    return _app(
        "Int.rec0", _lambda(_INT, claim),
        _lambda(_MAGNITUDE, nonnegative), _lambda(_MAGNITUDE, negative), b,
    )


def _add_general_equation():
    """``Int.add a b = Int.addGeneral a b`` for every signed pair."""
    add = _global("Int.add")
    general = _global("Int.addGeneral")

    def claim(a, b):
        return _eq(_INT, _app(add, a, b), _app(general, a, b))

    return _theorem(
        "Int.addEquation",
        _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _equation_term(a, b))),
    )


def _add_comm():
    """Legacy ``add_comm``: ``Int.add a b = Int.add b a``."""
    add = _global("Int.add")
    general = _global("Int.addGeneral")

    def claim(a, b):
        return _eq(_INT, _app(add, a, b), _app(add, b, a))

    def proof(a, b):
        left = _trans(
            _app(add, a, b), _app(general, a, b), _app(general, b, a),
            _app("Int.addEquation", a, b), _app("Int.addGeneralComm", a, b),
        )
        return _trans(
            _app(add, a, b), _app(general, b, a), _app(add, b, a), left,
            _app("eq_symm", _app(add, b, a), _app(general, b, a), _app("Int.addEquation", b, a)),
        )

    return _theorem(
        "add_comm",
        _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: proof(a, b))),
    )


def _add_comm_declarations():
    return [
        _carry_rewrite(),
        _pred_neg_nonnegative(), _add_general_zero_left(), _add_general_zero_right(),
        _pred_one_difference(), _add_general_one_right(), _add_general_equation(), _add_comm(),
    ]
