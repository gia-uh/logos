"""Checked compact multiplication equations used by the ring laws."""

from .arithmetic import _INT, _app, _global, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _ADD_GENERAL, _ADD_KIND, _MAGNITUDE, _POSITIVE, _int_literal, _magnitude_literal, _positive,
)
from .arithmetic_induction import _eq, _refl


def _magnitude_one_mul():
    zero = _magnitude_literal(0)

    def claim(m):
        return _eq(_MAGNITUDE, _app("Magnitude.mul", _magnitude_literal(1), m), m)

    return _theorem("Magnitude.oneMul", _pi(_MAGNITUDE, claim), _lambda(_MAGNITUDE, lambda m: _app(
        "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _refl(_MAGNITUDE, zero),
        _lambda(_POSITIVE, lambda p: _app("Positive.addZeroRight", p)), m,
    )))


def _negative_of_magnitude_successor():
    neg_succ = _global("Int.negSucc")

    def pred_succ(m):
        return _app("Magnitude.pred", _app("Magnitude.succ", m))

    def claim(m):
        return _eq(_INT, _app("Int.neg", _app("Int.nonneg", _app("Magnitude.succ", m))), _app(neg_succ, m))

    def proof(m):
        return _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _refl(_INT, _int_literal(-1)),
            _lambda(_POSITIVE, lambda p: _app(
                "Ring.congruence", _MAGNITUDE, _INT, neg_succ,
                pred_succ(_positive(p)), _positive(p), _app("Positive.predSucc", p),
            )), m,
        )

    return _theorem("Int.negNonnegativeSuccessor", _pi(_MAGNITUDE, claim), _lambda(_MAGNITUDE, proof))


def _int_transitivity():
    from .arithmetic import _arrow
    from .arithmetic_induction import _transport

    def arguments(make, build):
        return make(_INT, lambda x: make(_INT, lambda y: make(_INT, lambda z: build(x, y, z))))

    def claim(x, y, z):
        return _arrow(_eq(_INT, x, y), _arrow(_eq(_INT, y, z), _eq(_INT, x, z)))

    def proof(x, y, z):
        return _lambda(_eq(_INT, x, y), lambda first: _lambda(_eq(_INT, y, z), lambda second: _transport(
            _INT, y, z, second, lambda i: _eq(_INT, x, i), first,
        )))

    return _theorem("Ring.intTransitivity", arguments(_pi, claim), arguments(_lambda, proof))


def _mul_one_left():
    one = _int_literal(1)
    nonnegative = _global("Int.nonneg")

    def of(m, case):
        return _app("Int.nonnegativeAddendView", m, case)

    def classify(m):
        return _app("Int.classifyAddend", _app(nonnegative, m))

    def positive(m):
        def claim(n, case):
            from .arithmetic import _arrow
            return _eq(_INT, _app(
                "Int.addCase.rec0", _lambda(_ADD_KIND, lambda _: _arrow(_INT, _arrow(_INT, _INT))),
                _lambda(_INT, lambda _: _lambda(_INT, lambda _: _int_literal(0))),
                _lambda(_INT, lambda a: _lambda(_INT, lambda _: a)),
                _global("Int.mulGeneral"), case, one, _app(nonnegative, n),
            ), _app(nonnegative, n))

        return _app(
            "Int.nonnegativeAddendView.rec0",
            _lambda(_MAGNITUDE, lambda n: _lambda(_ADD_KIND, lambda c: _lambda(of(n, c), lambda _: claim(n, c)))),
            _refl(_INT, _int_literal(0)), _refl(_INT, one),
            _lambda(_MAGNITUDE, lambda n: _app(
                "Ring.congruence", _MAGNITUDE, _INT, nonnegative,
                _app("Magnitude.mul", _magnitude_literal(1), n), n, _app("Magnitude.oneMul", n),
            )), m, classify(m), _app("Int.classifyNonnegativeAddend", m),
        )

    def negative(m):
        absolute = _app("Magnitude.succ", m)
        product = _app("Magnitude.mul", _magnitude_literal(1), absolute)
        minus = _lambda(_MAGNITUDE, lambda n: _app("Int.neg", _app(nonnegative, n)))
        before = _app(minus, product)
        middle = _app(minus, absolute)
        after = _app("Int.negSucc", m)
        return _app(
            "Ring.intTransitivity", before, middle, after,
            _app("Ring.congruence", _MAGNITUDE, _INT, minus, product, absolute,
                 _app("Magnitude.oneMul", absolute)),
            _app("Int.negNonnegativeSuccessor", m),
        )

    def claim(i):
        return _eq(_INT, _app("Int.mul", one, i), i)

    return _theorem("Int.oneMul", _pi(_INT, claim), _lambda(_INT, lambda i: _app(
        "Int.rec0", _lambda(_INT, claim), _lambda(_MAGNITUDE, positive), _lambda(_MAGNITUDE, negative), i,
    )))


def _product_law_declarations():
    return [_magnitude_one_mul(), _negative_of_magnitude_successor(), _int_transitivity(), _mul_one_left()]
