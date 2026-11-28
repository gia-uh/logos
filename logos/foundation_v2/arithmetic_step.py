"""Checked inverse laws for compact integer steps."""

from .arithmetic import _INT, _app, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _DIGIT, _MAGNITUDE, _POSITIVE, _digit,
    _magnitude_literal, _positive, _positive_induct,
)
from .arithmetic_induction import _eq, _refl, _transport


def _congruence(domain, result, before, after, path, function):
    return _transport(
        domain, before, after, path,
        lambda x: _eq(result, function(before), function(x)),
        _refl(result, function(before)),
    )


def _positive_pred_succ():
    def claim(p):
        return _eq(_MAGNITUDE, _app("Positive.pred", _app("Positive.succ", p)), _positive(p))

    def method(lo, hi, ih):
        def more(d):
            return _app("Positive.more", d, hi)

        low_methods = [_refl(_MAGNITUDE, _positive(more(_digit(k)))) for k in range(7)]
        low_methods.append(_transport(
            _MAGNITUDE, _app("Positive.pred", _app("Positive.succ", hi)), _positive(hi), ih,
            lambda value: _eq(
                _MAGNITUDE,
                _app("Magnitude.joinDigit", _digit(7), _app("Positive.pred", _app("Positive.succ", hi))),
                _app("Magnitude.joinDigit", _digit(7), value),
            ),
            _refl(_MAGNITUDE, _app(
                "Magnitude.joinDigit", _digit(7), _app("Positive.pred", _app("Positive.succ", hi)),
            )),
        ))
        return _app("Digit.rec0", _lambda(_DIGIT, lambda d: claim(more(d))), *low_methods, lo)

    return _theorem(
        "Positive.predSucc", _pi(_POSITIVE, claim),
        _lambda(_POSITIVE, lambda p: _positive_induct(
            claim, [_refl(_MAGNITUDE, _magnitude_literal(k)) for k in range(1, 8)], method, p,
        )),
    )


def _magnitude_pred_succ():
    def claim(m):
        return _eq(_MAGNITUDE, _app("Magnitude.pred", _app("Magnitude.succ", m)), m)

    return _theorem(
        "Magnitude.predSucc", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim),
            _refl(_MAGNITUDE, _magnitude_literal(0)),
            _lambda(_POSITIVE, lambda p: _app("Positive.predSucc", p)),
            m,
        )),
    )


def _magnitude_succ_join_last():
    def before(m):
        return _app("Magnitude.joinDigit", _digit(7), m)

    def after(m):
        return _positive(_app("Positive.more", _digit(0), _app("Magnitude.asPositiveSucc", m)))

    def successor(m):
        return _app("Magnitude.succ", before(m))

    def claim(m):
        return _eq(_MAGNITUDE, successor(m), after(m))

    return _theorem(
        "Magnitude.succJoinLast", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim),
            _refl(_MAGNITUDE, after(_magnitude_literal(0))),
            _lambda(_POSITIVE, lambda p: _refl(_MAGNITUDE, after(_positive(p)))),
            m,
        )),
    )


def _positive_succ_pred():
    def pred(p):
        return _app("Positive.pred", p)

    def before(p):
        return _app("Magnitude.succ", pred(p))

    def claim(p):
        return _eq(_MAGNITUDE, before(p), _positive(p))

    def step(low, high, ih):
        def more(d):
            return _app("Positive.more", d, high)

        borrowed = pred(high)
        recovered = before(high)
        # Recover the positive high part from the magnitude equality.
        project = _app("Magnitude.getPositive", recovered)
        high_path = _congruence(
            _MAGNITUDE, _POSITIVE, recovered, _positive(high), ih,
            lambda m: _app("Magnitude.getPositive", m),
        )
        zero_case = _transport(
            _POSITIVE, project, high, high_path,
            lambda pos: _eq(
                _MAGNITUDE, before(more(_digit(0))),
                _positive(_app("Positive.more", _digit(0), pos)),
            ),
            _app("Magnitude.succJoinLast", borrowed),
        )
        return _app(
            "Digit.rec0", _lambda(_DIGIT, lambda d: claim(more(d))), zero_case,
            *[_refl(_MAGNITUDE, _positive(more(_digit(d)))) for d in range(1, 8)], low,
        )

    return _theorem(
        "Positive.succPred", _pi(_POSITIVE, claim),
        _lambda(_POSITIVE, lambda p: _positive_induct(
            claim, [_refl(_MAGNITUDE, _magnitude_literal(d)) for d in range(1, 8)], step, p,
        )),
    )


def _step_inverse(identifier, outer, inner, *, carry_on_negative):
    def claim(i):
        return _eq(_INT, _app(outer, _app(inner, i)), i)

    def signed(constructor, carry):
        def proof(m):
            def at(n):
                return claim(_app(constructor, n))

            def positive(p):
                if carry:
                    before = _app("Magnitude.succ", _app("Positive.pred", p))
                    path = _app("Positive.succPred", p)
                else:
                    before = _app("Positive.pred", _app("Positive.succ", p))
                    path = _app("Positive.predSucc", p)
                return _congruence(
                    _MAGNITUDE, _INT, before, _positive(p), path, lambda n: _app(constructor, n),
                )

            return _app(
                "Magnitude.rec0", _lambda(_MAGNITUDE, at),
                _refl(_INT, _app(constructor, _magnitude_literal(0))),
                _lambda(_POSITIVE, positive), m,
            )

        return _lambda(_MAGNITUDE, proof)

    return _theorem(
        identifier, _pi(_INT, claim),
        _lambda(_INT, lambda i: _app(
            "Int.rec0", _lambda(_INT, claim),
            signed("Int.nonneg", not carry_on_negative), signed("Int.negSucc", carry_on_negative), i,
        )),
    )


def _step_declarations():
    from .arithmetic_compact import _curried_definition, _magnitude_cases, _positive_literal

    return [
        _positive_pred_succ(),
        _magnitude_pred_succ(),
        _curried_definition(
            "Magnitude.getPositive", (_MAGNITUDE,), _POSITIVE,
            lambda m: _magnitude_cases(_POSITIVE, _positive_literal(1), lambda p: p, m),
        ),
        _curried_definition(
            "Magnitude.asPositiveSucc", (_MAGNITUDE,), _POSITIVE,
            lambda m: _app("Magnitude.getPositive", _app("Magnitude.succ", m)),
        ),
        _magnitude_succ_join_last(),
        _positive_succ_pred(),
        _step_inverse("Int.predSucc", "Int.pred", "Int.succ", carry_on_negative=True),
        _step_inverse("Int.succPred", "Int.succ", "Int.pred", carry_on_negative=False),
    ]


def _magnitude_successor_injective():
    from .arithmetic import _arrow

    def succ(m):
        return _app("Magnitude.succ", m)

    def pred(m):
        return _app("Magnitude.pred", m)

    def premise(a, b):
        return _eq(_MAGNITUDE, succ(a), succ(b))

    def proof(a, b, equality):
        at_a = _app("Magnitude.predSucc", a)
        to_b = _transport(
            _MAGNITUDE, succ(a), succ(b), equality,
            lambda each: _eq(_MAGNITUDE, pred(each), a), at_a,
        )
        left = _app("Magnitude.eqSymm", pred(succ(b)), a, to_b)
        return _transport(
            _MAGNITUDE, pred(succ(b)), b, _app("Magnitude.predSucc", b),
            lambda value: _eq(_MAGNITUDE, a, value), left,
        )

    return _theorem(
        "Magnitude.succInjective",
        _pi(_MAGNITUDE, lambda a: _pi(_MAGNITUDE, lambda b: _arrow(premise(a, b), _eq(_MAGNITUDE, a, b)))),
        _lambda(_MAGNITUDE, lambda a: _lambda(_MAGNITUDE, lambda b: _lambda(
            premise(a, b), lambda equality: proof(a, b, equality),
        ))),
    )


def _magnitude_zero_not_successor():
    from .arithmetic import _arrow, _global, _universe

    zero = _magnitude_literal(0)
    unit = _global("Order.unit")
    false = _global("logic.False")

    def succ(m):
        return _app("Magnitude.succ", m)

    def discriminator(m):
        universe = _universe()
        return _app(
            "Magnitude.rec1", _lambda(_MAGNITUDE, lambda _: universe),
            unit, _lambda(_POSITIVE, lambda _: false), m,
        )

    def claim(m):
        return _arrow(_eq(_MAGNITUDE, zero, succ(m)), false)

    def reject(m):
        return _lambda(_eq(_MAGNITUDE, zero, succ(m)), lambda impossible: _transport(
            _MAGNITUDE, zero, succ(m), impossible, discriminator, _app("Order.tt"),
        ))

    return _theorem(
        "Magnitude.zeroNotSucc", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim),
            reject(zero), _lambda(_POSITIVE, lambda p: reject(_positive(p))), m,
        )),
    )


def _magnitude_step_injectivity_declarations():
    return [_magnitude_successor_injective(), _magnitude_zero_not_successor()]
