"""Propositional equations for compact magnitude addition.

The last declarations add the checked sign lemma for ``Int.add``.  Its right
dispatch classifies the addend as zero, one or general; the general arm is
``Int.addGeneral``, which adds the two absolute magnitudes and then applies the
sign of the sum.  The proof first checks the same theorem for an arbitrary
magnitude sum ``add : Magnitude -> Magnitude -> Magnitude`` (the ``Int.addBy``
variant of the same dispatch), where no concrete addition program is unfolded.
The legacy ``add_nonneg`` is then that checked theorem at ``Magnitude.add``;
the final conversion only compares the two addition dispatches, which are
definitionally the same term.

Both hypotheses are eliminated by the shape of their integer: a non-negative
integer is ``Int.nonneg`` of a magnitude, and ``Int.le 0 (Int.negSucc m)`` is
the empty type.  In the non-negative branch the indexed right-addend view
``Int.classifyNonnegativeAddend`` fixes which fast path ``Int.classifyAddend``
selects, so the zero case is the premise itself, the one case is
``Int.zeroLeNonnegative`` at the successor magnitude, and the general case is
``Int.zeroLeNonnegative`` at whatever magnitude the abstract sum returns.
"""

from .arithmetic import _INT, _app, _arrow, _global, _inductive, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _ADD_GENERAL, _ADD_KIND, _ADD_ONE, _ADD_ZERO, _DIGIT, _MAGNITUDE, _POSITIVE,
    _curried_definition, _digit, _int_literal, _keep_left, _magnitude_literal, _positive,
    _positive_induct, _positive_literal,
)
from .arithmetic_induction import _eq, _refl, _transport

_EMPTY = _global("Order.empty")
_ADD_SUM = _arrow(_MAGNITUDE, _arrow(_MAGNITUDE, _MAGNITUDE))


def _add_low(a, b, high):
    return _app("Magnitude.addLow", a, b, high)


def _join(d, m):
    return _app("Magnitude.joinDigit", _digit(d), m)


def _succ(m):
    return _app("Magnitude.succ", m)


def _join_succ(d):
    def next_value(high):
        if d < 7:
            return _join(d + 1, high)
        return _join(0, _succ(high))

    def claim(high):
        return _eq(_MAGNITUDE, _succ(_join(d, high)), next_value(high))

    return _theorem(
        f"Magnitude.joinSucc{d}", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda high: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim),
            _refl(_MAGNITUDE, next_value(_magnitude_literal(0))),
            _lambda(_POSITIVE, lambda p: _refl(_MAGNITUDE, next_value(_positive(p)))),
            high,
        )),
    )


def _add_low_succ(d):
    def left(b, high):
        return _add_low(_digit((d + 1) % 8), b, _succ(high) if d == 7 else high)

    def claim(b, high):
        return _eq(_MAGNITUDE, _succ(_add_low(_digit(d), b, high)), left(b, high))

    def method(b, high):
        total = d + b
        return _app(f"Magnitude.joinSucc{total % 8}", _succ(high) if total >= 8 else high)

    return _theorem(
        f"Magnitude.addLowSucc{d}", _pi(_DIGIT, lambda b: _pi(_MAGNITUDE, lambda high: claim(b, high))),
        _lambda(_DIGIT, lambda b: _lambda(_MAGNITUDE, lambda high: _app(
            "Digit.rec0", _lambda(_DIGIT, lambda n: claim(n, high)),
            *[method(n, high) for n in range(8)], b,
        ))),
    )


def _add_one_left():
    one = _positive_literal(1)

    def claim(n):
        return _eq(_MAGNITUDE, _succ(n), _app("Positive.add", one, n))

    def proof(p):
        def more(low, high, _):
            return _app(
                "Digit.rec0",
                _lambda(_DIGIT, lambda d: claim(_positive(_app("Positive.more", d, high)))),
                *[_app(f"Magnitude.joinSucc{d}", _positive(high)) for d in range(8)],
                low,
            )

        return _positive_induct(
            lambda pos: claim(_positive(pos)),
            [_app(f"Magnitude.joinSucc{d}", _magnitude_literal(0)) for d in range(1, 8)],
            more, p,
        )

    return _theorem(
        "Positive.addOneLeft", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda n: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _refl(_MAGNITUDE, _positive(one)),
            _lambda(_POSITIVE, proof), n,
        )),
    )


def _le_zero(value):
    return _app("Int.le", _int_literal(0), value)


def _absurd(result, proof):
    return _app("Order.empty.rec0", _lambda(_EMPTY, lambda _: result), proof)


def _select_addition_by(add, case, left, right):
    binary = _arrow(_INT, _arrow(_INT, _INT))
    return _app(
        "Int.addCase.rec0", _lambda(_ADD_KIND, lambda _: binary),
        _keep_left(), _lambda(_INT, lambda i: _lambda(_INT, lambda _: _app("Int.succ", i))),
        _app("Int.addGeneralBy", add), case, left, right,
    )


def _add_general_by_definition():
    return _curried_definition(
        "Int.addGeneralBy", (_ADD_SUM, _INT, _INT), _INT,
        lambda add, a, b: _app(
            "Int.addGeneralByStrategy", add, _global("Int.difference"), a, b,
        ),
    )


def _add_with_case_by_definition():
    return _curried_definition(
        "Int.addWithCaseBy", (_ADD_SUM, _ADD_KIND, _INT, _INT), _INT, _select_addition_by,
    )


def _add_by_definition():
    return _curried_definition(
        "Int.addBy", (_ADD_SUM, _INT, _INT), _INT,
        lambda add, a, b: _app(
            "Int.addWithCaseBy", add, _app("Int.classifyAddend", b), a, b,
        ),
    )


def _add_nonneg_for():
    """``0 <= a`` and ``0 <= b`` imply ``0 <= Int.addBy add a b``."""

    def goal(add, a, b):
        return _le_zero(_app("Int.addBy", add, a, b))

    def nonnegative_b(add, n, hypothesis):
        """The right addend is ``Int.nonneg``; the cited view fixes its fast path."""

        def case_claim(m, case):
            return _le_zero(_app(
                "Int.addWithCaseBy", add, case,
                _app("Int.nonneg", n), _app("Int.nonneg", m),
            ))

        zero = hypothesis
        one = _app("Int.zeroLeNonnegative", _app("Magnitude.succ", n))
        other = _lambda(_MAGNITUDE, lambda m: _app(
            "Int.zeroLeNonnegative", _app(add, n, m),
        ))

        return _lambda(_MAGNITUDE, lambda m: _lambda(
            _le_zero(_app("Int.nonneg", m)),
            lambda _: _app(
                "Int.nonnegativeAddendView.rec0",
                _lambda(_MAGNITUDE, lambda index: _lambda(_ADD_KIND, lambda case: _lambda(
                    _app("Int.nonnegativeAddendView", index, case),
                    lambda _: case_claim(index, case),
                ))),
                zero, one, other,
                m, _app("Int.classifyAddend", _app("Int.nonneg", m)),
                _app("Int.classifyNonnegativeAddend", m),
            ),
        ))

    def negative_b(add, n):
        def result(m):
            return goal(add, _app("Int.nonneg", n), _app("Int.negSucc", m))

        return _lambda(_MAGNITUDE, lambda m: _lambda(
            _le_zero(_app("Int.negSucc", m)),
            lambda empty: _absurd(result(m), empty),
        ))

    def motive_b(add, n):
        return _lambda(_INT, lambda value: _pi(
            _le_zero(value), lambda _: goal(add, _app("Int.nonneg", n), value),
        ))

    def nonnegative_a(add, b):
        return _lambda(_MAGNITUDE, lambda n: _lambda(
            _le_zero(_app("Int.nonneg", n)),
            lambda hypothesis: _lambda(
                _le_zero(b), lambda second: _app(
                    _app(
                        "Int.rec0", motive_b(add, n),
                        nonnegative_b(add, n, hypothesis),
                        negative_b(add, n), b,
                    ),
                    second,
                ),
            ),
        ))

    def negative_a(add, b):
        def result(n):
            return goal(add, _app("Int.negSucc", n), b)

        return _lambda(_MAGNITUDE, lambda n: _lambda(
            _le_zero(_app("Int.negSucc", n)),
            lambda empty: _lambda(_le_zero(b), lambda _: _absurd(result(n), empty)),
        ))

    def motive_a(add, b):
        return _lambda(_INT, lambda value: _pi(
            _le_zero(value), lambda _: _pi(
                _le_zero(b), lambda _: goal(add, value, b),
            ),
        ))

    def proof(add, a, b):
        return _lambda(_le_zero(a), lambda first: _lambda(
            _le_zero(b), lambda second: _app(
                _app(
                    _app(
                        "Int.rec0", motive_a(add, b),
                        nonnegative_a(add, b), negative_a(add, b), a,
                    ),
                    first,
                ),
                second,
            ),
        ))

    return _theorem(
        "add_nonneg_for",
        _pi(_ADD_SUM, lambda add: _pi(
            _INT, lambda a: _pi(_INT, lambda b: _pi(
                _le_zero(a), lambda _: _pi(
                    _le_zero(b), lambda _: goal(add, a, b),
                ),
            )),
        )),
        _lambda(_ADD_SUM, lambda add: _lambda(
            _INT, lambda a: _lambda(_INT, lambda b: proof(add, a, b)),
        )),
    )


def _add_nonneg():
    """The legacy ``add_nonneg`` at ``Magnitude.add``."""

    def claim(a, b):
        return _pi(_le_zero(a), lambda _: _pi(
            _le_zero(b), lambda _: _le_zero(_app("Int.add", a, b)),
        ))

    return _theorem(
        "add_nonneg",
        _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _le_zero(a), lambda first: _lambda(
                _le_zero(b), lambda second: _app(
                    _app(_app("add_nonneg_for", _global("Magnitude.add"), a, b), first),
                    second,
                ),
            ),
        ))),
    )


def _nonnegative_addition_declarations():
    return [
        _add_general_by_definition(),
        _add_with_case_by_definition(),
        _add_by_definition(),
        _add_nonneg_for(),
        _add_nonneg(),
    ]


def _addition_declarations():
    return [
        *[_join_succ(d) for d in range(8)],
        *[_add_low_succ(d) for d in range(8)],
        _add_one_left(),
        _positive_add_zero_right(),
        _nonnegative_add_zero_left(),
        *_addend_view_declarations(),
        *_add_one_nonnegative_declarations(),
        *_nonnegative_addition_declarations(),
    ]


def _nonnegative_add_zero_left():
    zero = _int_literal(0)

    def result(m):
        return _app("Int.nonneg", m)

    def claim(m):
        return _eq(_INT, _app("Int.add", zero, result(m)), result(m))

    def positive(p):
        return _positive_induct(
            lambda n: claim(_positive(n)),
            [_refl(_INT, _int_literal(d)) for d in range(1, 8)],
            lambda low, high, _: _refl(_INT, result(_positive(_app("Positive.more", low, high)))),
            p,
        )

    return _theorem(
        "Int.addZeroLeftNonnegative", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _refl(_INT, zero), _lambda(_POSITIVE, positive), m,
        )),
    )


def _nonnegative(magnitude):
    return _app("Int.nonneg", magnitude)


def _nonnegative_addend(magnitude):
    return _app("Int.classifyAddend", _nonnegative(magnitude))


def _addend_view(magnitude, case):
    return _app("Int.nonnegativeAddendView", magnitude, case)


def _select_addition(case, left, right):
    binary = _arrow(_INT, _arrow(_INT, _INT))
    return _app(
        "Int.addCase.rec0", _lambda(_ADD_KIND, lambda _: binary),
        _keep_left(), _lambda(_INT, lambda i: _lambda(_INT, lambda _: _app("Int.succ", i))),
        _global("Int.addGeneral"), case, left, right,
    )


def _addend_view_declarations():
    zero, one = _magnitude_literal(0), _magnitude_literal(1)
    basis = _inductive("Int.nonnegativeAddendView", [
        ("Int.nonnegativeAddendView.zero", (), (zero, _ADD_ZERO)),
        ("Int.nonnegativeAddendView.one", (), (one, _ADD_ONE)),
        ("Int.nonnegativeAddendView.other", (_MAGNITUDE,), ({"tag": "var", "index": 0}, _ADD_GENERAL)),
    ], indices=(_MAGNITUDE, _ADD_KIND))

    def claim(m):
        return _addend_view(m, _nonnegative_addend(m))

    def other(m):
        return _app("Int.nonnegativeAddendView.other", m)

    def positive(p):
        return _positive_induct(
            lambda n: claim(_positive(n)),
            [_global("Int.nonnegativeAddendView.one"), *[other(_magnitude_literal(n)) for n in range(2, 8)]],
            lambda lo, hi, _: other(_positive(_app("Positive.more", lo, hi))),
            p,
        )

    witness = _theorem(
        "Int.classifyNonnegativeAddend", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _global("Int.nonnegativeAddendView.zero"),
            _lambda(_POSITIVE, positive), m,
        )),
    )
    return [basis, _curried_definition("Int.addWithCase", (_ADD_KIND, _INT, _INT), _INT, _select_addition), witness]


def _one_addition_case(m, case):
    return _eq(_INT, _nonnegative(_succ(m)), _app(
        "Int.addWithCase", case, _int_literal(1), _nonnegative(m),
    ))


def _prove_add_one_nonnegative(m):
    return _app(
        "Int.nonnegativeAddendView.rec0",
        _lambda(_MAGNITUDE, lambda n: _lambda(_ADD_KIND, lambda c: _lambda(
            _addend_view(n, c), lambda _: _one_addition_case(n, c),
        ))),
        _refl(_INT, _int_literal(1)), _refl(_INT, _int_literal(2)),
        _lambda(_MAGNITUDE, lambda n: _app("Int.addOneNonnegativeGeneral", n)),
        m, _nonnegative_addend(m), _app("Int.classifyNonnegativeAddend", m),
    )


def _add_one_nonnegative_declarations():
    def general(m):
        successor = _succ(m)
        total = _app("Positive.add", _positive_literal(1), m)
        return _transport(
            _MAGNITUDE, successor, total, _app("Positive.addOneLeft", m),
            lambda value: _eq(_INT, _nonnegative(successor), _nonnegative(value)),
            _refl(_INT, _nonnegative(successor)),
        )

    return [
        _theorem(
            "Int.addOneNonnegativeGeneral", _pi(_MAGNITUDE, lambda m: _one_addition_case(m, _ADD_GENERAL)),
            _lambda(_MAGNITUDE, general),
        ),
        _theorem(
            "Int.addOneNonnegative",
            _pi(_MAGNITUDE, lambda m: _eq(
                _INT, _nonnegative(_succ(m)), _app("Int.add", _int_literal(1), _nonnegative(m)),
            )),
            _lambda(_MAGNITUDE, _prove_add_one_nonnegative),
        ),
    ]


def _positive_add_zero_right():
    zero = _magnitude_literal(0)

    def claim(p):
        return _eq(_MAGNITUDE, _app("Positive.add", p, zero), _positive(p))

    return _theorem(
        "Positive.addZeroRight", _pi(_POSITIVE, claim),
        _lambda(_POSITIVE, lambda p: _positive_induct(
            claim, [_refl(_MAGNITUDE, _magnitude_literal(d)) for d in range(1, 8)],
            lambda low, high, _: _refl(_MAGNITUDE, _positive(_app("Positive.more", low, high))), p,
        )),
    )
