"""Compact integer comparison and checked introduction rules."""

from .arithmetic import (
    _app, _global, _inductive, _lambda, _pi, _theorem, _universe,
)
from .arithmetic_compact import (
    _DIGIT, _INT, _MAGNITUDE, _POSITIVE, _curried_definition,
    _digit_pair_table, _int_cases, _int_literal, _magnitude_cases,
    _magnitude_literal, _positive, _positive_induct,
)

_UNIT = _global("Order.unit")
_TT = _global("Order.tt")
_EMPTY = _global("Order.empty")
_CMP = _global("Order.comparison")
_LT = _global("Order.less")
_EQ = _global("Order.equal")
_GT = _global("Order.greater")
_U0 = _universe()


def _ordering_cases(result, less, equal, greater, value, *, sort=0):
    return _app(
        f"Order.comparison.rec{sort}", _lambda(_CMP, lambda _: result),
        less, equal, greater, value,
    )


def _absurd(result, proof):
    return _app("Order.empty.rec0", _lambda(_EMPTY, lambda _: result), proof)


def _compare_digits(a, b):
    return _digit_pair_table(_CMP, a, b, lambda x, y: _LT if x < y else _GT if x > y else _EQ)


def _lexicographic(high, low):
    return _ordering_cases(_CMP, _LT, low, _GT, high)


def _positive_comparison_methods():
    result = _pi(_POSITIVE, lambda _: _CMP)

    def compare_low(low, high_comparison, right):
        return _app("Order.lex", high_comparison, _app("Digit.compare", low, _app("Positive.low", right)))

    terminal = _lambda(_DIGIT, lambda low: _lambda(_POSITIVE, lambda p: compare_low(
        low, _magnitude_cases(_CMP, _EQ, lambda _: _LT, _app("Positive.high", p)), p,
    )))
    more = _lambda(_DIGIT, lambda low: _lambda(_POSITIVE, lambda _: _lambda(
        result, lambda previous: _lambda(_POSITIVE, lambda p: compare_low(
            low, _magnitude_cases(_CMP, _GT, lambda upper: _app(previous, upper), _app("Positive.high", p)),
            p,
        )),
    )))
    return result, terminal, more


def _compare_positive(a, b):
    result, terminal, more = _positive_comparison_methods()
    return _app("Positive.fold", result, a, terminal, more, b)


def _compare_magnitude(a, b):
    return _magnitude_cases(
        _CMP, _magnitude_cases(_CMP, _EQ, lambda _: _LT, b),
        lambda x: _magnitude_cases(_CMP, _GT, lambda y: _app("Positive.compare", x, y), b),
        a,
    )


def _compare_int(a, b):
    return _int_cases(
        _CMP,
        lambda x: _int_cases(
            _CMP, lambda y: _app("Magnitude.compare", x, y), lambda _: _GT, b,
        ),
        lambda x: _int_cases(
            _CMP, lambda _: _LT, lambda y: _app("Magnitude.compare", y, x), b,
        ),
        a,
    )


def _int_order(a, b, *, strict):
    accept = _accept_lt if strict else _accept_le
    return accept(_app("Int.compare", a, b))


def _int_le(a, b):
    return _app("Int.le", a, b)


def _int_lt(a, b):
    return _app("Int.lt", a, b)


def _accept_le(comparison):
    return _ordering_cases(_U0, _UNIT, _UNIT, _EMPTY, comparison, sort=1)


def _accept_lt(comparison):
    return _ordering_cases(_U0, _UNIT, _EMPTY, _EMPTY, comparison, sort=1)


def _lex_le():
    def claim(high):
        return _pi(_CMP, lambda low: _pi(
            _accept_le(high), lambda _: _pi(
                _accept_le(low), lambda _: _accept_le(_app("Order.lex", high, low)),
            ),
        ))

    return _theorem(
        "Order.lexLe", _pi(_CMP, claim),
        _lambda(_CMP, lambda high: _app(
            "Order.comparison.rec0", _lambda(_CMP, claim),
            _lambda(_CMP, lambda low: _lambda(_UNIT, lambda _: _lambda(_accept_le(low), lambda _: _TT))),
            _lambda(_CMP, lambda low: _lambda(_UNIT, lambda _: _lambda(_accept_le(low), lambda proof: proof))),
            _lambda(_CMP, lambda low: _lambda(_EMPTY, lambda bad: _lambda(_accept_le(low), lambda _: bad))),
            high,
        )),
    )


def _le_refl_digit():
    def claim(digit):
        return _accept_le(_app("Digit.compare", digit, digit))

    return _theorem(
        "Digit.leRefl", _pi(_DIGIT, claim),
        _lambda(_DIGIT, lambda d: _app("Digit.rec0", _lambda(_DIGIT, claim), *([_TT] * 8), d)),
    )


def _le_refl_positive():
    def claim(p):
        return _accept_le(_app("Positive.compare", p, p))

    def step(low, high, ih):
        return _app(
            "Order.lexLe", _app("Positive.compare", high, high),
            _app("Digit.compare", low, low), ih, _app("Digit.leRefl", low),
        )

    return _theorem(
        "Positive.leRefl", _pi(_POSITIVE, claim),
        _lambda(_POSITIVE, lambda p: _positive_induct(claim, [_TT] * 7, step, p)),
    )


def _le_refl_magnitude():
    def claim(m):
        return _accept_le(_app("Magnitude.compare", m, m))

    return _theorem(
        "Magnitude.leRefl", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _TT,
            _lambda(_POSITIVE, lambda p: _app("Positive.leRefl", p)), m,
        )),
    )


def _le_refl():
    return _theorem(
        "le_refl", _pi(_INT, lambda a: _int_le(a, a)),
        _lambda(_INT, lambda a: _app(
            "Int.rec0", _lambda(_INT, lambda x: _int_le(x, x)),
            _lambda(_MAGNITUDE, lambda n: _app("Magnitude.leRefl", n)),
            _lambda(_MAGNITUDE, lambda n: _app("Magnitude.leRefl", n)), a,
        )),
    )


def _literal_lt_weaken(value):
    """``0 < a`` from ``k < a`` for one positive ground literal ``k``.

    The proof is structural, not a transitivity chain: a non-negative ``a`` is
    either zero (which refutes ``k < 0`` for a positive ``k``) or positive
    (which is exactly ``0 < a``); a negative ``a`` refutes ``k < a`` outright.
    """

    literal = _int_literal(value)
    zero = _int_literal(0)

    def claim(a):
        return _pi(_int_lt(literal, a), lambda _: _int_lt(zero, a))

    def nonnegative(m):
        def zero_case():
            return _lambda(
                _int_lt(literal, _app("Int.nonneg", _magnitude_literal(0))),
                lambda bad: _absurd(
                    _int_lt(zero, _app("Int.nonneg", _magnitude_literal(0))), bad,
                ),
            )

        def positive_case(p):
            return _lambda(
                _int_lt(literal, _app("Int.nonneg", _positive(p))),
                lambda _: _TT,
            )

        return _app(
            "Magnitude.rec0",
            _lambda(_MAGNITUDE, lambda mm: claim(_app("Int.nonneg", mm))),
            zero_case(), _lambda(_POSITIVE, positive_case), m,
        )

    def negative(m):
        return _lambda(
            _int_lt(literal, _app("Int.negSucc", m)),
            lambda bad: _absurd(_int_lt(zero, _app("Int.negSucc", m)), bad),
        )

    name = "literalLtWeaken_" + str(value)
    return _theorem(
        name, _pi(_INT, claim),
        _lambda(_INT, lambda a: _app(
            "Int.rec0", _lambda(_INT, claim),
            _lambda(_MAGNITUDE, nonnegative), _lambda(_MAGNITUDE, negative), a,
        )),
    )


def _literal_lt_weaken_declarations(value):
    return [_literal_lt_weaken(value)]


def _zero_le_nonnegative():
    def claim(m):
        return _int_le(_int_literal(0), _app("Int.nonneg", m))

    return _theorem(
        "Int.zeroLeNonnegative", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _TT,
            _lambda(_POSITIVE, lambda _: _TT), m,
        )),
    )


def _order_declarations():
    return [
        _inductive("Order.unit", [("Order.tt", (), ())]),
        _inductive("Order.empty", []),
        _inductive("Order.comparison", [
            ("Order.less", (), ()), ("Order.equal", (), ()), ("Order.greater", (), ()),
        ], eliminators=(0, 1)),
        _curried_definition("Order.lex", (_CMP, _CMP), _CMP, _lexicographic),
        _curried_definition("Digit.compare", (_DIGIT, _DIGIT), _CMP, _compare_digits),
        _curried_definition("Positive.compare", (_POSITIVE, _POSITIVE), _CMP, _compare_positive),
        _curried_definition("Magnitude.compare", (_MAGNITUDE, _MAGNITUDE), _CMP, _compare_magnitude),
        _curried_definition("Int.compare", (_INT, _INT), _CMP, _compare_int),
        _curried_definition("Int.le", (_INT, _INT), _U0, lambda a, b: _int_order(a, b, strict=False)),
        _curried_definition("Int.lt", (_INT, _INT), _U0, lambda a, b: _int_order(a, b, strict=True)),
        _lex_le(),
        _le_refl_digit(),
        _le_refl_positive(),
        _le_refl_magnitude(),
        _le_refl(),
        _zero_le_nonnegative(),
        *_lt_to_le(),
    ]


def _lift_comparison_law(identifier, math_claim, comparison_lemma):
    return _theorem(
        identifier, _pi(_INT, lambda a: _pi(_INT, lambda b: math_claim(a, b))),
        _lambda(_INT, lambda a: _lambda(
            _INT, lambda b: _app(comparison_lemma, _app("Int.compare", a, b)),
        )),
    )


def _lt_to_le():
    def claim(c):
        return _pi(_accept_lt(c), lambda _: _accept_le(c))

    lemma = _theorem(
        "Order.ltToLe", _pi(_CMP, claim),
        _lambda(_CMP, lambda c: _app(
            "Order.comparison.rec0", _lambda(_CMP, claim),
            _lambda(_UNIT, lambda proof: proof),
            _lambda(_EMPTY, lambda _: _TT),
            _lambda(_EMPTY, lambda proof: proof),
            c,
        )),
    )
    law = _lift_comparison_law(
        "lt_to_le", lambda a, b: _pi(_int_lt(a, b), lambda _: _int_le(a, b)), "Order.ltToLe",
    )
    return [lemma, law]


_FALSE = _global("logic.False")
_OR = "logic.Or.0.0"


def _not(type_):
    return _pi(type_, lambda _: _FALSE)


def _or(a, b):
    return _app(_OR, a, b)


def _lt_dne():
    def claim(c):
        return _pi(_not(_not(_accept_lt(c))), lambda _: _accept_lt(c))

    def refute(double_negation):
        return _app(
            "logic.False.elim.0", _lambda(_FALSE, lambda _: _EMPTY),
            _app(double_negation, _lambda(_EMPTY, lambda empty: _absurd(_FALSE, empty))),
        )

    lemma = _theorem(
        "Order.ltDne", _pi(_CMP, claim),
        _lambda(_CMP, lambda c: _app(
            "Order.comparison.rec0", _lambda(_CMP, claim),
            _lambda(_not(_not(_UNIT)), lambda _: _TT),
            _lambda(_not(_not(_EMPTY)), refute),
            _lambda(_not(_not(_EMPTY)), refute), c,
        )),
    )
    law = _lift_comparison_law(
        "lt_dne", lambda a, b: _pi(_not(_not(_int_lt(a, b))), lambda _: _int_lt(a, b)),
        "Order.ltDne",
    )
    return [lemma, law]


def _lt_decidable():
    def claim(c):
        return _or(_accept_lt(c), _not(_accept_lt(c)))

    false_branch = _app(
        f"{_OR}.right", _EMPTY, _not(_EMPTY),
        _lambda(_EMPTY, lambda empty: _absurd(_FALSE, empty)),
    )
    lemma = _theorem(
        "Order.ltDecidable", _pi(_CMP, claim),
        _lambda(_CMP, lambda c: _app(
            "Order.comparison.rec0", _lambda(_CMP, claim),
            _app(f"{_OR}.left", _UNIT, _not(_UNIT), _TT),
            false_branch, false_branch, c,
        )),
    )
    law = _lift_comparison_law(
        "lt_decidable", lambda a, b: _or(_int_lt(a, b), _not(_int_lt(a, b))),
        "Order.ltDecidable",
    )
    return [lemma, law]


def _logic_order_declarations():
    """Require the shared Prelude’s False, Or and Eq families and eliminators."""
    from .arithmetic_order_soundness import _strict_inequality_declarations

    return [*_lt_dne(), *_lt_decidable(), *_irreflexivity(), *_strict_inequality_declarations()]


def _lex_not_lt():
    def claim(high):
        return _pi(_CMP, lambda low: _pi(
            _not(_accept_lt(high)), lambda _: _pi(
                _not(_accept_lt(low)), lambda _: _not(_accept_lt(_app("Order.lex", high, low))),
            ),
        ))

    def on_less(low):
        return _lambda(_not(_UNIT), lambda no_high: _lambda(
            _not(_accept_lt(low)), lambda _: no_high,
        ))

    def on_equal(low):
        return _lambda(_not(_EMPTY), lambda _: _lambda(_not(_accept_lt(low)), lambda proof: proof))

    def on_greater(low):
        return _lambda(_not(_EMPTY), lambda no_high: _lambda(_not(_accept_lt(low)), lambda _: no_high))

    return _theorem(
        "Order.lexNotLt", _pi(_CMP, claim),
        _lambda(_CMP, lambda high: _app(
            "Order.comparison.rec0", _lambda(_CMP, claim),
            _lambda(_CMP, on_less), _lambda(_CMP, on_equal), _lambda(_CMP, on_greater), high,
        )),
    )


def _irreflexivity():
    false_from_order = _lambda(_EMPTY, lambda bad: _absurd(_FALSE, bad))

    def digit_claim(d):
        return _not(_accept_lt(_app("Digit.compare", d, d)))

    digit = _theorem(
        "Digit.ltIrrefl", _pi(_DIGIT, digit_claim),
        _lambda(_DIGIT, lambda d: _app(
            "Digit.rec0", _lambda(_DIGIT, digit_claim), *([false_from_order] * 8), d,
        )),
    )

    def positive_claim(p):
        return _not(_accept_lt(_app("Positive.compare", p, p)))

    def positive_step(low, high, ih):
        return _app(
            "Order.lexNotLt", _app("Positive.compare", high, high),
            _app("Digit.compare", low, low), ih, _app("Digit.ltIrrefl", low),
        )

    positive = _theorem(
        "Positive.ltIrrefl", _pi(_POSITIVE, positive_claim),
        _lambda(_POSITIVE, lambda p: _positive_induct(
            positive_claim, [false_from_order] * 7, positive_step, p,
        )),
    )

    def magnitude_claim(m):
        return _not(_accept_lt(_app("Magnitude.compare", m, m)))

    magnitude_proof = _theorem(
        "Magnitude.ltIrrefl", _pi(_MAGNITUDE, magnitude_claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, magnitude_claim), false_from_order,
            _lambda(_POSITIVE, lambda p: _app("Positive.ltIrrefl", p)), m,
        )),
    )

    def integer_claim(a):
        return _not(_int_lt(a, a))

    magnitude_lemma = _lambda(_MAGNITUDE, lambda m: _app("Magnitude.ltIrrefl", m))
    law = _theorem(
        "lt_irrefl", _pi(_INT, integer_claim),
        _lambda(_INT, lambda a: _app(
            "Int.rec0", _lambda(_INT, integer_claim), magnitude_lemma, magnitude_lemma, a,
        )),
    )

    return [_lex_not_lt(), digit, positive, magnitude_proof, law]
