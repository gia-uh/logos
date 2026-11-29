"""Checked non-negativity of floor division for non-negative numerators.

``Int.div`` is the compact signed floor division from ``arithmetic_compact``.
For a non-negative numerator and a positive divisor, the sign dispatch in
``Int.div`` always selects the non-negative branch, whose result is
``Int.nonneg`` of the unsigned quotient.

The unsigned quotient is the only part that has to be abstract: the proof is
first checked for an arbitrary ``divide : Magnitude -> Magnitude -> divResult``
(the ``Int.divBy`` variant of the same dispatch), where no concrete division
program is ever unfolded.  The legacy ``div_nonneg`` is then that checked
theorem at ``Magnitude.divide``; the final conversion only compares the two
signed dispatches, which are definitionally the same term.
"""

from .arithmetic import _app, _arrow, _definition, _global, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _DIV_RESULT, _INT, _MAGNITUDE, _POSITIVE, _div_split, _int_literal,
    _magnitude_cases, _signed_magnitudes,
)

_EMPTY = _global("Order.empty")
_ZERO = _int_literal(0)
_DIVIDE = _arrow(_MAGNITUDE, _arrow(_MAGNITUDE, _DIV_RESULT))


def _le_zero(value):
    return _app("Int.le", _ZERO, value)


def _lt_zero(value):
    return _app("Int.lt", _ZERO, value)


def _absurd(result, proof):
    return _app("Order.empty.rec0", _lambda(_EMPTY, lambda _: result), proof)


def _floor_with_divide(divide, negative, numerator, denominator):
    """``_floor_with_magnitudes`` with the unsigned quotient abstracted."""

    def positive_denominator(_):
        def signed_result(quotient, remainder):
            if not negative:
                return _app("Int.nonneg", quotient)
            return _magnitude_cases(
                _INT, _app("Int.neg", _app("Int.nonneg", quotient)),
                lambda _: _app("Int.negSucc", quotient), remainder,
            )

        return _div_split(
            _INT, signed_result, _app(divide, numerator, denominator),
        )

    return _magnitude_cases(_INT, _int_literal(0), positive_denominator, denominator)


def _div_by(divide, a, b):
    return _signed_magnitudes(
        a, b, lambda negative, numerator, denominator: _floor_with_divide(
            divide, negative, numerator, denominator,
        ),
    )


def _div_by_definition():
    return _definition(
        "Int.divBy", _arrow(_DIVIDE, _arrow(_INT, _arrow(_INT, _INT))),
        _lambda(_DIVIDE, lambda divide: _lambda(
            _INT, lambda a: _lambda(_INT, lambda b: _div_by(divide, a, b)),
        )),
    )


def _quotient(x):
    """The non-negative floor quotient selected by the signed dispatch."""
    return _app(
        "Magnitude.divResult.rec0", _lambda(_DIV_RESULT, lambda _: _INT),
        _lambda(_MAGNITUDE, lambda q: _lambda(
            _MAGNITUDE, lambda _: _app("Int.nonneg", q),
        )),
        x,
    )


def _quotient_nonnegative():
    """Every unsigned division result has a non-negative signed quotient."""

    def claim(x):
        return _le_zero(_quotient(x))

    return _theorem(
        "Magnitude.divResultNonnegative", _pi(_DIV_RESULT, claim),
        _lambda(_DIV_RESULT, lambda x: _app(
            "Magnitude.divResult.rec0", _lambda(_DIV_RESULT, claim),
            _lambda(_MAGNITUDE, lambda q: _lambda(
                _MAGNITUDE, lambda _: _app("Int.zeroLeNonnegative", q),
            )),
            x,
        )),
    )


def _divisor_positive():
    """A positive divisor selects the non-negative quotient branch."""

    def claim(divide, n, p):
        return _le_zero(_app(
            "Int.divBy", divide, _app("Int.nonneg", n),
            _app("Int.nonneg", _app("Magnitude.positive", p)),
        ))

    return _theorem(
        "Int.divByNonnegativePositive",
        _pi(_DIVIDE, lambda divide: _pi(
            _MAGNITUDE, lambda n: _pi(_POSITIVE, lambda p: claim(divide, n, p)),
        )),
        _lambda(_DIVIDE, lambda divide: _lambda(_MAGNITUDE, lambda n: _lambda(
            _POSITIVE, lambda p: _app(
                "Magnitude.divResultNonnegative",
                _app(divide, n, _app("Magnitude.positive", p)),
            ),
        ))),
    )


def _dividend_nonnegative():
    """With a non-negative numerator, any non-negative divisor is safe."""

    def claim(divide, n, d):
        return _le_zero(_app(
            "Int.divBy", divide, _app("Int.nonneg", n), _app("Int.nonneg", d),
        ))

    def proof(divide, n, d):
        return _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, lambda d: claim(divide, n, d)),
            _app("Int.zeroLeNonnegative", _global("Magnitude.zero")),
            _lambda(_POSITIVE, lambda p: _app("Int.divByNonnegativePositive", divide, n, p)),
            d,
        )

    return _theorem(
        "Int.divByNonnegativeNonnegative",
        _pi(_DIVIDE, lambda divide: _pi(
            _MAGNITUDE, lambda n: _pi(_MAGNITUDE, lambda d: claim(divide, n, d)),
        )),
        _lambda(_DIVIDE, lambda divide: _lambda(_MAGNITUDE, lambda n: _lambda(
            _MAGNITUDE, lambda d: proof(divide, n, d),
        ))),
    )


def _divisor_nonnegative():
    """A non-negative divisor keeps the dividend's non-negative sign."""

    def claim(divide, n, d):
        return _pi(_lt_zero(_app("Int.nonneg", d)), lambda _: _le_zero(_app(
            "Int.divBy", divide, _app("Int.nonneg", n), _app("Int.nonneg", d),
        )))

    def proof(divide, n, d):
        return _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, lambda d: claim(divide, n, d)),
            _lambda(_lt_zero(_app("Int.nonneg", _global("Magnitude.zero"))), lambda empty: _absurd(
                _le_zero(_app("Int.divBy", divide, _app("Int.nonneg", n),
                              _app("Int.nonneg", _global("Magnitude.zero")))),
                empty,
            )),
            _lambda(_POSITIVE, lambda p: _lambda(
                _lt_zero(_app("Int.nonneg", _app("Magnitude.positive", p))),
                lambda _: _app("Int.divByNonnegativePositive", divide, n, p),
            )),
            d,
        )

    return _theorem(
        "Int.divByNonnegativeDivisor",
        _pi(_DIVIDE, lambda divide: _pi(
            _MAGNITUDE, lambda n: _pi(_MAGNITUDE, lambda d: claim(divide, n, d)),
        )),
        _lambda(_DIVIDE, lambda divide: _lambda(_MAGNITUDE, lambda n: _lambda(
            _MAGNITUDE, lambda d: proof(divide, n, d),
        ))),
    )


def _div_nonneg_for():
    """``0 <= a`` and ``0 < b`` imply ``0 <= Int.divBy divide a b``."""

    def claim(divide, a, b):
        return _pi(_le_zero(a), lambda _: _pi(
            _lt_zero(b), lambda _: _le_zero(_app("Int.divBy", divide, a, b)),
        ))

    def nonnegative_method(divide, b):
        def divisor_method(n):
            def nonnegative_divisor(d):
                return _app("Int.divByNonnegativeDivisor", divide, n, d)

            def negative_divisor(d):
                return _lambda(_lt_zero(_app("Int.negSucc", d)), lambda empty: _absurd(
                    _le_zero(_app("Int.divBy", divide, _app("Int.nonneg", n),
                                  _app("Int.negSucc", d))),
                    empty,
                ))

            def divisor_case(hypothesis):
                return _app(
                    _app(
                        "Int.rec0",
                        _lambda(_INT, lambda divisor: _pi(
                            _lt_zero(divisor), lambda _: _le_zero(_app(
                                "Int.divBy", divide, _app("Int.nonneg", n), divisor,
                            )),
                        )),
                        _lambda(_MAGNITUDE, nonnegative_divisor),
                        _lambda(_MAGNITUDE, negative_divisor),
                        b,
                    ),
                    hypothesis,
                )

            return _lambda(_le_zero(_app("Int.nonneg", n)), lambda _: _lambda(
                _lt_zero(b), divisor_case,
            ))

        return _lambda(_MAGNITUDE, divisor_method)

    def negative_method(divide, b):
        return _lambda(_MAGNITUDE, lambda n: _lambda(
            _le_zero(_app("Int.negSucc", n)), lambda empty: _lambda(
                _lt_zero(b),
                lambda _: _absurd(
                    _le_zero(_app("Int.divBy", divide, _app("Int.negSucc", n), b)),
                    empty,
                ),
            ),
        ))

    def motive(divide, b):
        return _lambda(_INT, lambda dividend: _pi(
            _le_zero(dividend), lambda _: _pi(
                _lt_zero(b), lambda _: _le_zero(_app("Int.divBy", divide, dividend, b)),
            ),
        ))

    return _theorem(
        "div_nonneg_for",
        _pi(_DIVIDE, lambda divide: _pi(_INT, lambda a: _pi(
            _INT, lambda b: claim(divide, a, b),
        ))),
        _lambda(_DIVIDE, lambda divide: _lambda(_INT, lambda a: _lambda(
            _INT, lambda b: _lambda(_le_zero(a), lambda nonnegative: _lambda(
                _lt_zero(b), lambda positive: _app(
                    _app(
                        _app("Int.rec0", motive(divide, b),
                             nonnegative_method(divide, b), negative_method(divide, b), a),
                        nonnegative,
                    ),
                    positive,
                ),
            )),
        ))),
    )


def _div_nonneg():
    """The legacy ``div_nonneg`` at ``Magnitude.divide``."""

    def claim(a, b):
        return _pi(_le_zero(a), lambda _: _pi(
            _lt_zero(b), lambda _: _le_zero(_app("Int.div", a, b)),
        ))

    return _theorem(
        "div_nonneg",
        _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _le_zero(a), lambda nonnegative: _lambda(
                _lt_zero(b), lambda positive: _app(
                    _app(
                        _app("div_nonneg_for", _global("Magnitude.divide"), a, b),
                        nonnegative,
                    ),
                    positive,
                ),
            ),
        ))),
    )


def _div_nonneg_total_for():
    """``0 <= a`` and ``0 <= b`` imply ``0 <= Int.divBy divide a b``.

    The compact wire division is total: a zero denominator magnitude selects
    the zero quotient in ``_floor_with_magnitudes``, so the sign of the result
    is non-negative even at ``b = 0``.  This is the law the source uses for a
    dividend that is only known to be non-negative; it is not a replacement
    for the guarded ``div_nonneg`` law, and source division by zero is still
    refused by the separate execution conditions.
    """

    def claim(divide, a, b):
        return _pi(_le_zero(a), lambda _: _pi(
            _le_zero(b), lambda _: _le_zero(_app("Int.divBy", divide, a, b)),
        ))

    def nonnegative_a(divide, b):
        def nonnegative_b(n):
            def nonnegative_divisor(d):
                return _lambda(_le_zero(_app("Int.nonneg", d)), lambda _: _app(
                    "Int.divByNonnegativeNonnegative", divide, n, d,
                ))

            def negative_divisor(d):
                return _lambda(_le_zero(_app("Int.negSucc", d)), lambda empty: _absurd(
                    _le_zero(_app("Int.divBy", divide, _app("Int.nonneg", n),
                                  _app("Int.negSucc", d))),
                    empty,
                ))

            def divisor_case(hypothesis):
                return _app(
                    _app(
                        "Int.rec0",
                        _lambda(_INT, lambda divisor: _pi(
                            _le_zero(divisor), lambda _: _le_zero(_app(
                                "Int.divBy", divide, _app("Int.nonneg", n), divisor,
                            )),
                        )),
                        _lambda(_MAGNITUDE, nonnegative_divisor),
                        _lambda(_MAGNITUDE, negative_divisor),
                        b,
                    ),
                    hypothesis,
                )

            return _lambda(_le_zero(_app("Int.nonneg", n)), lambda _: _lambda(
                _le_zero(b), divisor_case,
            ))

        return _lambda(_MAGNITUDE, nonnegative_b)

    def negative_a(divide, b):
        return _lambda(_MAGNITUDE, lambda n: _lambda(
            _le_zero(_app("Int.negSucc", n)), lambda empty: _lambda(
                _le_zero(b),
                lambda _: _absurd(
                    _le_zero(_app("Int.divBy", divide, _app("Int.negSucc", n), b)),
                    empty,
                ),
            ),
        ))

    def motive(divide, b):
        return _lambda(_INT, lambda dividend: _pi(
            _le_zero(dividend), lambda _: _pi(
                _le_zero(b), lambda _: _le_zero(_app("Int.divBy", divide, dividend, b)),
            ),
        ))

    return _theorem(
        "div_nonneg_total_for",
        _pi(_DIVIDE, lambda divide: _pi(_INT, lambda a: _pi(
            _INT, lambda b: claim(divide, a, b),
        ))),
        _lambda(_DIVIDE, lambda divide: _lambda(_INT, lambda a: _lambda(
            _INT, lambda b: _lambda(_le_zero(a), lambda nonnegative_a_hypothesis: _lambda(
                _le_zero(b), lambda nonnegative_b_hypothesis: _app(
                    _app(
                        _app("Int.rec0", motive(divide, b),
                             nonnegative_a(divide, b), negative_a(divide, b), a),
                        nonnegative_a_hypothesis,
                    ),
                    nonnegative_b_hypothesis,
                ),
            )),
        ))),
    )


def _div_nonneg_total():
    """The legacy-style total sign law at the computational ``Int.div``."""

    def claim(a, b):
        return _pi(_le_zero(a), lambda _: _pi(
            _le_zero(b), lambda _: _le_zero(_app("Int.div", a, b)),
        ))

    return _theorem(
        "div_nonneg_total",
        _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _le_zero(a), lambda nonnegative_a_hypothesis: _lambda(
                _le_zero(b), lambda nonnegative_b_hypothesis: _app(
                    _app(
                        _app("div_nonneg_total_for", _global("Magnitude.divide"), a, b),
                        nonnegative_a_hypothesis,
                    ),
                    nonnegative_b_hypothesis,
                ),
            ),
        ))),
    )


def _division_declarations():
    from .arithmetic_division_lt import _division_lt_declarations

    return [
        _div_by_definition(),
        _quotient_nonnegative(),
        _divisor_positive(),
        _dividend_nonnegative(),
        _divisor_nonnegative(),
        _div_nonneg_for(),
        _div_nonneg(),
        _div_nonneg_total_for(),
        _div_nonneg_total(),
        *_division_lt_declarations(),
    ]
