"""Checked operational equivalence for the compact positive-number fold."""

from .arithmetic import _app, _arrow, _lambda, _pi, _theorem, _universe
from .arithmetic_compact import _DIGIT, _POSITIVE, _digit, _positive_induct
from .arithmetic_induction import _eq, _refl, _transport


def _direct_fold(result, p, terminal, step):
    return _positive_induct(
        lambda _: result, [_app(terminal, _digit(d)) for d in range(1, 8)],
        lambda low, high, ih: _app(step, low, high, ih),
        p,
    )


def _positive_fold_equivalence():
    def bind(make, body):
        return make(_universe(), lambda result: make(
            _arrow(_DIGIT, result), lambda terminal: make(
                _arrow(_DIGIT, _arrow(_POSITIVE, _arrow(result, result))),
                lambda step: make(_POSITIVE, lambda p: body(result, terminal, step, p)),
            ),
        ))

    def claim(result, terminal, step, p):
        return _eq(
            result, _app("Positive.fold", result, p, terminal, step),
            _direct_fold(result, p, terminal, step),
        )

    def proof(result, terminal, step, p):
        def method(low, high, ih):
            factored = _app("Positive.fold", result, high, terminal, step)
            direct = _direct_fold(result, high, terminal, step)
            lhs = _app(step, low, high, factored)
            return _transport(
                result, factored, direct, ih,
                lambda tail: _eq(result, lhs, _app(step, low, high, tail)),
                _refl(result, lhs),
            )

        return _positive_induct(
            lambda q: claim(result, terminal, step, q),
            [_refl(result, _app(terminal, _digit(d))) for d in range(1, 8)],
            method, p,
        )

    return _theorem("Positive.foldAgrees", bind(_pi, claim), bind(_lambda, proof))


def _fold_equivalence_declarations():
    """Require the shared logic.Eq.0 family and eliminator."""
    return [_positive_fold_equivalence()]
