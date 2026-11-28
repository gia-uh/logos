"""Checked compact multiplication equations used by the ring laws."""

from .arithmetic import _INT, _app, _global, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _MAGNITUDE, _POSITIVE, _int_literal, _magnitude_literal, _positive,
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


def _product_law_declarations():
    return [_magnitude_one_mul(), _negative_of_magnitude_successor()]
