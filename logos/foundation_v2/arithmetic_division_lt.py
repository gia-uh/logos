"""Strict upper bound of an exact floor division by the ground radix-8 divisor 35.

``Int.div`` is the compact signed floor division.  This module proves the
specialization of the core ``div_lt`` law that the frozen row-63 adapt loop
actually uses::

    0 < a -> 1 < 35 -> a // 35 < a

The scope is deliberate.  A universal ``a // b < a`` would have to reason about
the remainder of an arbitrary symbolic divisor, which the compact division
program computes by seven conditional subtractions per digit.  For the ground
divisor 35 (any divisor at least 8 works the same way) a single base-8 input
digit gives quotient zero, and that first step is a closed computation.

The argument is the radix-length one, not a lemma about remainder arithmetic:

* ``Magnitude.divide`` folds ``Magnitude.divDigit`` over the input digits.
  Every step appends one low digit to the running quotient with
  ``Magnitude.joinDigit`` and never removes a digit.
* ``Magnitude.compare`` on positives compares the high suffixes first, so
  appending a digit to a smaller suffix keeps the whole number smaller
  (``Magnitude.joinCompareLess``).
* The first digit of a positive numerator already produces quotient zero, so
  the quotient has strictly fewer base-8 digits and compares less regardless
  of the digits appended after it (``Magnitude.divide35Less``).

Nothing here unfolds the seven interior subtractions of ``Magnitude.divDigit``:
``Magnitude.divDigitQuotient`` only records that the next quotient is one
``joinDigit`` of the previous one, whatever digit the interior subtraction
returns.  Existing definitions, ``Int.div``, ``Int.lt`` and the guard literals
are preserved exactly.
"""

from .arithmetic import _app, _arrow, _global, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _DIGIT, _DIV_RESULT, _INT, _MAGNITUDE, _POSITIVE, _int_literal,
    _magnitude_literal, _positive_induct, _positive_literal,
)
from .arithmetic_induction import _eq, _refl, _transport
from .arithmetic_order import _CMP, _EMPTY, _LT, _TT, _accept_lt

_ZERO = _global("Magnitude.zero")

# The ground denominator is the same radix-8 positive literal the source uses.
_DENOMINATOR = _positive_literal(35)
_DENOMINATOR_MAGNITUDE = _app("Magnitude.positive", _DENOMINATOR)
_DENOMINATOR_INT = _app("Int.nonneg", _DENOMINATOR_MAGNITUDE)
_ZERO_INT = _int_literal(0)
_ONE_INT = _int_literal(1)


def _compare(left, right):
    return _app("Magnitude.compare", left, right)


def _join(digit, value):
    return _app("Magnitude.joinDigit", digit, value)


def _positive(value):
    return _app("Magnitude.positive", value)


def _more(low, high):
    return _app("Positive.more", low, high)


def _div_result(quotient, remainder):
    return _app("Magnitude.divPair", quotient, remainder)


def _quotient(result):
    """The quotient magnitude of a ``Magnitude.divResult``."""

    return _app(
        "Magnitude.divResult.rec0", _lambda(_DIV_RESULT, lambda _: _MAGNITUDE),
        _lambda(_MAGNITUDE, lambda q: _lambda(_MAGNITUDE, lambda _: q)),
        result,
    )


def _split(result_type, builder, value):
    """``Magnitude.divResult.rec0`` with a two-argument result builder."""

    return _app(
        "Magnitude.divResult.rec0", _lambda(_DIV_RESULT, lambda _: result_type),
        _lambda(_MAGNITUDE, lambda q: _lambda(_MAGNITUDE, lambda r: builder(q, r))),
        value,
    )


def _div_digit(denominator, low, previous):
    return _app("Magnitude.divDigit", denominator, low, previous)


def _divide(numerator):
    return _app("Magnitude.divide", _positive(numerator), _DENOMINATOR_MAGNITUDE)


def _interior(denominator, low, remainder):
    """The seven-subtraction state inside one ``Magnitude.divDigit`` step."""

    state = _div_result(_magnitude_literal(0), _join(low, remainder))
    for _ in range(7):
        state = _app("Magnitude.trySubtract", denominator, state)
    return state


def _symm(domain, a, b, path):
    return _app(
        "logic.Eq.0.elim.0", domain, a,
        _lambda(domain, lambda x: _lambda(
            _eq(domain, a, x), lambda _: _eq(domain, x, a),
        )),
        _refl(domain, a), b, path,
    )


def _join_compare_less():
    """Appending one digit keeps a magnitude below a longer one.

    ``Magnitude.compare m (positive high) = less`` implies
    ``Magnitude.compare (joinDigit q m) (positive (more low high)) = less``.
    """

    def claim(digit, value, low, high):
        return _arrow(
            _eq(_CMP, _compare(value, _positive(high)), _LT),
            _eq(_CMP, _compare(_join(digit, value), _positive(_more(low, high))), _LT),
        )

    def zero_digit(digit, low, high):
        def branch(_value):
            return _refl(_CMP, _LT)

        return _lambda(_eq(_CMP, _compare(_ZERO, _positive(high)), _LT), lambda _: _app(
            "Digit.rec0",
            _lambda(_DIGIT, lambda q: _eq(
                _CMP, _compare(_join(q, _ZERO), _positive(_more(low, high))), _LT,
            )),
            *[branch(value) for value in range(8)], digit,
        ))

    def positive_digit(digit, low, high, value):
        inner = _app("Positive.compare", value, high)
        lower = _app("Digit.compare", digit, low)

        def body(hypothesis):
            return _transport(
                _CMP, _LT, inner,
                _symm(_CMP, inner, _LT, hypothesis),
                lambda order: _eq(_CMP, _app("Order.lex", order, lower), _LT),
                _refl(_CMP, _LT),
            )

        return _lambda(_eq(_CMP, _compare(_positive(value), _positive(high)), _LT), body)

    return _theorem(
        "Magnitude.joinCompareLess",
        _pi(_DIGIT, lambda digit: _pi(_MAGNITUDE, lambda value: _pi(
            _DIGIT, lambda low: _pi(_POSITIVE, lambda high: claim(digit, value, low, high)),
        ))),
        _lambda(_DIGIT, lambda digit: _lambda(_MAGNITUDE, lambda value: _lambda(
            _DIGIT, lambda low: _lambda(_POSITIVE, lambda high: _app(
                "Magnitude.rec0",
                _lambda(_MAGNITUDE, lambda other: claim(digit, other, low, high)),
                zero_digit(digit, low, high),
                _lambda(_POSITIVE, lambda p: positive_digit(digit, low, high, p)),
                value,
            )),
        ))),
    )


def _div_digit_quotient():
    """The quotient of one digit step is one ``joinDigit`` of the old quotient.

    No interior subtraction is unfolded: ``Magnitude.divDigit`` returns the
    split of its seven-subtraction state, and whichever magnitude that state
    carries contributes exactly one low digit through ``Magnitude.low``.
    """

    def claim(denominator, low, old, remainder):
        return _eq(
            _MAGNITUDE,
            _quotient(_div_digit(denominator, low, _div_result(old, remainder))),
            _join(_app("Magnitude.low", _quotient(_interior(denominator, low, remainder))), old),
        )

    def proof(denominator, low, old, remainder):
        inner = _interior(denominator, low, remainder)

        def builder(digit, rest):
            return _div_result(_join(_app("Magnitude.low", digit), old), rest)

        def step(result):
            return _split(_DIV_RESULT, builder, result)

        motive = _lambda(_DIV_RESULT, lambda result: _eq(
            _MAGNITUDE,
            _quotient(step(result)),
            _join(_app("Magnitude.low", _quotient(result)), old),
        ))
        branch = _lambda(_MAGNITUDE, lambda digit: _lambda(
            _MAGNITUDE, lambda _: _refl(
                _MAGNITUDE, _join(_app("Magnitude.low", digit), old),
            ),
        ))
        return _app("Magnitude.divResult.rec0", motive, branch, inner)

    return _theorem(
        "Magnitude.divDigitQuotient",
        _pi(_MAGNITUDE, lambda denominator: _pi(_DIGIT, lambda low: _pi(
            _MAGNITUDE, lambda old: _pi(_MAGNITUDE, lambda remainder: claim(
                denominator, low, old, remainder,
            )),
        ))),
        _lambda(_MAGNITUDE, lambda denominator: _lambda(_DIGIT, lambda low: _lambda(
            _MAGNITUDE, lambda old: _lambda(_MAGNITUDE, lambda remainder: proof(
                denominator, low, old, remainder,
            )),
        ))),
    )


def _div_digit_compare_less():
    """One digit step of the fixed divisor keeps the quotient below the input."""

    def hypothesis(low, high, result):
        return _eq(
            _CMP, _compare(_quotient(result), _positive(high)), _LT,
        )

    def claim(low, high, result):
        return _arrow(
            hypothesis(low, high, result),
            _eq(
                _CMP,
                _compare(_quotient(_div_digit(_DENOMINATOR_MAGNITUDE, low, result)),
                         _positive(_more(low, high))),
                _LT,
            ),
        )

    def branch(low, high, old, remainder):
        join_term = _join(
            _app("Magnitude.low", _quotient(_interior(_DENOMINATOR_MAGNITUDE, low, remainder))),
            old,
        )
        div_term = _quotient(_div_digit(
            _DENOMINATOR_MAGNITUDE, low, _div_result(old, remainder),
        ))

        def body(hypothesis_proof):
            equation = _app("Magnitude.divDigitQuotient", _DENOMINATOR_MAGNITUDE,
                            low, old, remainder)
            joined = _app("Magnitude.joinCompareLess",
                          _app("Magnitude.low", _quotient(_interior(
                              _DENOMINATOR_MAGNITUDE, low, remainder))),
                          old, low, high, hypothesis_proof)
            return _transport(
                _MAGNITUDE, join_term, div_term,
                _symm(_MAGNITUDE, div_term, join_term, equation),
                lambda value: _eq(_CMP, _compare(value, _positive(_more(low, high))), _LT),
                joined,
            )

        return _lambda(hypothesis(low, high, _div_result(old, remainder)), body)

    return _theorem(
        "Magnitude.divDigitCompareLess",
        _pi(_DIGIT, lambda low: _pi(_POSITIVE, lambda high: _pi(
            _DIV_RESULT, lambda result: claim(low, high, result),
        ))),
        _lambda(_DIGIT, lambda low: _lambda(_POSITIVE, lambda high: _lambda(
            _DIV_RESULT, lambda result: _app(
                "Magnitude.divResult.rec0",
                _lambda(_DIV_RESULT, lambda item: claim(low, high, item)),
                _lambda(_MAGNITUDE, lambda old: _lambda(
                    _MAGNITUDE, lambda remainder: branch(low, high, old, remainder),
                )),
                result,
            ),
        ))),
    )


def _divide_35_less():
    """``Magnitude.compare (quotient of p by 35) p = less`` for positive ``p``."""

    def claim(numerator):
        return _eq(
            _CMP, _compare(_quotient(_divide(numerator)), _positive(numerator)), _LT,
        )

    def step(low, high, hypothesis):
        return _app(
            "Magnitude.divDigitCompareLess", low, high, _divide(high), hypothesis,
        )

    return _theorem(
        "Magnitude.divide35Less",
        _pi(_POSITIVE, claim),
        _lambda(_POSITIVE, lambda numerator: _positive_induct(
            claim, [_refl(_CMP, _LT) for _ in range(7)], step, numerator,
        )),
    )


def _absurd(result, proof):
    return _app("Order.empty.rec0", _lambda(_EMPTY, lambda _: result), proof)


def _div_split_nonnegative():
    """The Int floor dispatch of a non-negative division is ``Int.nonneg`` of the quotient.

    The two sides are different eliminations of the same ``divResult``, so this
    is stated for an arbitrary result and proved by its single constructor.
    """

    def signed_result(quotient, remainder):
        return _app("Int.nonneg", quotient)

    def claim(result):
        return _eq(
            _INT,
            _split(_INT, signed_result, result),
            _app("Int.nonneg", _quotient(result)),
        )

    return _theorem(
        "Int.divSplitNonnegative",
        _pi(_DIV_RESULT, claim),
        _lambda(_DIV_RESULT, lambda result: _app(
            "Magnitude.divResult.rec0", _lambda(_DIV_RESULT, claim),
            _lambda(_MAGNITUDE, lambda quotient: _lambda(
                _MAGNITUDE, lambda _: _refl(_INT, _app("Int.nonneg", quotient)),
            )),
            result,
        )),
    )


def _congr_int_compare(left, right, equality, other):
    """Congruence of ``Int.compare`` in its first argument."""

    return _app(
        "logic.Eq.0.elim.0", _INT, left,
        _lambda(_INT, lambda value: _lambda(
            _eq(_INT, left, value), lambda _: _eq(
                _CMP, _app("Int.compare", left, other),
                _app("Int.compare", value, other),
            ),
        )),
        _refl(_CMP, _app("Int.compare", left, other)), right, equality,
    )


def _trivial_guard(_proof):
    return _TT


def _div_lt_35():
    """The exact archived law application: ``0 < a -> 1 < 35 -> a // 35 < a``."""

    def claim(value):
        return _pi(
            _app("Int.lt", _ZERO_INT, value),
            lambda _: _pi(
                _app("Int.lt", _ONE_INT, _DENOMINATOR_INT),
                lambda _: _app("Int.lt", _app("Int.div", value, _DENOMINATOR_INT), value),
            ),
        )

    def nonnegative(magnitude):
        return _app(
            "Magnitude.rec0",
            _lambda(_MAGNITUDE, lambda value: claim(_app("Int.nonneg", value))),
            _lambda(_app("Int.lt", _ZERO_INT, _app("Int.nonneg", _ZERO)),
                    lambda zero_guard: _lambda(
                        _app("Int.lt", _ONE_INT, _DENOMINATOR_INT),
                        lambda guard: _absurd(
                            _app("Int.lt",
                                 _app("Int.div", _app("Int.nonneg", _ZERO), _DENOMINATOR_INT),
                                 _app("Int.nonneg", _ZERO)),
                            zero_guard,
                        ),
                    )),
            _lambda(_POSITIVE, lambda p: _lambda(
                _app("Int.lt", _ZERO_INT, _app("Int.nonneg", _positive(p))),
                lambda _: _lambda(
                    _app("Int.lt", _ONE_INT, _DENOMINATOR_INT),
                    lambda guard: _positive_division(p, guard),
                ),
            )),
            magnitude,
        )

    def _positive_division(p, guard):
        numerator = _app("Int.nonneg", _positive(p))
        divided = _app("Int.div", numerator, _DENOMINATOR_INT)
        quotient = _app("Int.nonneg", _quotient(_divide(p)))
        comparison = _compare(_quotient(_divide(p)), _positive(p))
        # ``a // 35`` is the non-negative quotient of the exact division program.
        split_equality = _app("Int.divSplitNonnegative", _divide(p))
        compare_equality = _congr_int_compare(
            divided, quotient, split_equality, numerator,
        )
        # The quotient has fewer base-8 digits, so the comparison is ``less``.
        less_equality = _app("Magnitude.divide35Less", p)
        accepted = _transport(
            _CMP, _LT, comparison,
            _symm(_CMP, comparison, _LT, less_equality),
            lambda order: _accept_lt(order),
            _trivial_guard(guard),
        )
        integer_comparison = _app("Int.compare", divided, numerator)
        return _transport(
            _CMP, _app("Int.compare", quotient, numerator), integer_comparison,
            _symm(_CMP, integer_comparison, _app("Int.compare", quotient, numerator),
                  compare_equality),
            lambda order: _accept_lt(order),
            accepted,
        )

    def negative(magnitude):
        return _lambda(
            _app("Int.lt", _ZERO_INT, _app("Int.negSucc", magnitude)),
            lambda negative_guard: _lambda(
                _app("Int.lt", _ONE_INT, _DENOMINATOR_INT),
                lambda guard: _absurd(
                    _app("Int.lt",
                         _app("Int.div", _app("Int.negSucc", magnitude), _DENOMINATOR_INT),
                         _app("Int.negSucc", magnitude)),
                    negative_guard,
                ),
            ),
        )

    return _theorem(
        "div_lt_35",
        _pi(_INT, claim),
        _lambda(_INT, lambda value: _app(
            "Int.rec0", _lambda(_INT, claim),
            _lambda(_MAGNITUDE, nonnegative), _lambda(_MAGNITUDE, negative), value,
        )),
    )


def _division_lt_declarations():
    return [
        _join_compare_less(),
        _div_digit_quotient(),
        _div_digit_compare_less(),
        _divide_35_less(),
        _div_split_nonnegative(),
        _div_lt_35(),
    ]
