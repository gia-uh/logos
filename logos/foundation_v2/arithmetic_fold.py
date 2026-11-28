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


def _positive_comparison_equivalence():
    from .arithmetic_order import _CMP, _positive_comparison_methods

    result, terminal, step = _positive_comparison_methods()

    def direct(a):
        return _direct_fold(result, a, terminal, step)

    def folded(a):
        return _app("Positive.fold", result, a, terminal, step)

    def comparison(a, b):
        return _app("Positive.compare", a, b)

    def claim(a, b):
        return _eq(_CMP, comparison(a, b), _app(direct(a), b))

    def proof(a, b):
        return _transport(
            result, folded(a), direct(a), _app("Positive.foldAgrees", result, terminal, step, a),
            lambda method: _eq(_CMP, comparison(a, b), _app(method, b)),
            _refl(_CMP, comparison(a, b)),
        )

    return _theorem(
        "Positive.compareFoldAgrees", _pi(_POSITIVE, lambda a: _pi(_POSITIVE, lambda b: claim(a, b))),
        _lambda(_POSITIVE, lambda a: _lambda(_POSITIVE, lambda b: proof(a, b))),
    )


def _signed_addition_equivalence():
    from .arithmetic import _INT
    from .arithmetic_compact import _MAGNITUDE, _MAGNITUDE_DIFFERENCE, _MAGNITUDE_SUM, _int_cases

    def direct(add, difference, a, b):
        return _int_cases(
            _INT,
            lambda x: _int_cases(
                _INT,
                lambda y: _app("Int.nonneg", _app(add, x, y)),
                lambda y: _app("Int.pred", _app(difference, x, y)),
                b,
            ),
            lambda x: _int_cases(
                _INT,
                lambda y: _app("Int.pred", _app(difference, y, x)),
                lambda y: _app("Int.negSucc", _app("Magnitude.succ", _app(add, x, y))),
                b,
            ),
            a,
        )

    def factored(add, difference, a, b):
        return _app("Int.addGeneralByStrategy", add, difference, a, b)

    def claim(add, difference, a, b):
        return _eq(_INT, factored(add, difference, a, b), direct(add, difference, a, b))

    def prove(add, difference, a):
        def motive(x):
            return _pi(_INT, lambda b: claim(add, difference, x, b))

        def choose_right(x, sign):
            left = _app(sign, x)
            return _lambda(_INT, lambda b: _app(
                "Int.rec0", _lambda(_INT, lambda y: claim(add, difference, left, y)),
                _lambda(_MAGNITUDE, lambda y: _refl(_INT, factored(add, difference, left, _app("Int.nonneg", y)))),
                _lambda(_MAGNITUDE, lambda y: _refl(_INT, factored(add, difference, left, _app("Int.negSucc", y)))),
                b,
            ))

        return _app(
            "Int.rec0", _lambda(_INT, motive),
            _lambda(_MAGNITUDE, lambda m: choose_right(m, "Int.nonneg")),
            _lambda(_MAGNITUDE, lambda m: choose_right(m, "Int.negSucc")),
            a,
        )

    def bind(make, body):
        return make(_MAGNITUDE_SUM, lambda add: make(_MAGNITUDE_DIFFERENCE, lambda diff: make(
            _INT, lambda a: body(add, diff, a),
        )))

    return _theorem(
        "Int.addGeneralByStrategyAgrees",
        bind(_pi, lambda add, diff, a: _pi(_INT, lambda b: claim(add, diff, a, b))),
        bind(_lambda, prove),
    )
