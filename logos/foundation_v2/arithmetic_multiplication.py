"""Checked non-negativity of the compact signed product.

``Int.mul`` is the compact signed multiplication from ``arithmetic_compact``.
Its right dispatch classifies the addend as zero, one or general; the general
arm is ``Int.mulGeneral``, which multiplies the two absolute magnitudes and
then applies the sign of the product.

The proof first checks the same theorem for an arbitrary magnitude product
``multiply : Magnitude -> Magnitude -> Magnitude`` (the ``Int.mulBy`` variant
of the same dispatch), where no concrete multiplication program is unfolded.
The legacy ``mul_nonneg`` is then that checked theorem at ``Magnitude.mul``;
the final conversion only compares the two product dispatches, which are
definitionally the same term.

Both hypotheses are eliminated by the shape of their integer: a non-negative
integer is ``Int.nonneg`` of a magnitude, and ``Int.le 0 (Int.negSucc m)`` is
the empty type.  In the non-negative branch the product's sign dispatch always
selects the non-negative arm, so ``Int.zeroLeNonnegative`` closes the goal for
whatever magnitude the abstract unsigned product returns.  The zero and one
fast paths are the ``Int.addCase`` zero and left projections of that same
dispatch, so the proof never has to unfold the unsigned product program.
"""

from .arithmetic import _app, _arrow, _definition, _global, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _ADD_KIND, _INT, _MAGNITUDE, _POSITIVE, _int_literal, _keep_left,
    _positive, _positive_induct, _positive_literal,
)

_EMPTY = _global("Order.empty")
_SIGN = _global("Int.sign")
_MAGNITUDE_PRODUCT = _arrow(_MAGNITUDE, _arrow(_MAGNITUDE, _MAGNITUDE))


def _le_zero(value):
    return _app("Int.le", _int_literal(0), value)


def _absurd(result, proof):
    return _app("Order.empty.rec0", _lambda(_EMPTY, lambda _: result), proof)


def _signed_product(multiply, a, b):
    product = _app("Int.nonneg", _app(
        multiply, _app("Int.absMagnitude", a), _app("Int.absMagnitude", b),
    ))
    select = _app(
        "Int.sign.rec0", _lambda(_SIGN, lambda _: _arrow(_INT, _INT)),
        _lambda(_INT, lambda value: value), _global("Int.neg"),
        _app("Int.productSign", a, b),
    )
    return _app(select, product)


def _mul_general_by(multiply):
    return _lambda(_INT, lambda a: _lambda(
        _INT, lambda b: _signed_product(multiply, a, b),
    ))


def _mul_general_by_definition():
    return _definition(
        "Int.mulGeneralBy",
        _arrow(_MAGNITUDE_PRODUCT, _arrow(_INT, _arrow(_INT, _INT))),
        _lambda(_MAGNITUDE_PRODUCT, _mul_general_by),
    )


def _mul_dispatch(a, b, general):
    binary = _arrow(_INT, _arrow(_INT, _INT))
    selected = _app(
        "Int.addCase.rec0", _lambda(_ADD_KIND, lambda _: binary),
        _lambda(_INT, lambda _: _lambda(
            _INT, lambda _: _int_literal(0),
        )),
        _keep_left(), general, _app("Int.classifyAddend", b),
    )
    return _app(selected, a, b)


def _mul_by(multiply):
    return _lambda(_INT, lambda a: _lambda(
        _INT, lambda b: _mul_dispatch(a, b, _app("Int.mulGeneralBy", multiply)),
    ))


def _mul_by_definition():
    return _definition(
        "Int.mulBy", _arrow(_MAGNITUDE_PRODUCT, _arrow(_INT, _arrow(_INT, _INT))),
        _lambda(_MAGNITUDE_PRODUCT, _mul_by),
    )


def _mul_nonneg_for():
    """``0 <= a`` and ``0 <= b`` imply ``0 <= Int.mulBy multiply a b``."""

    def goal(multiply, a, b):
        return _le_zero(_app("Int.mulBy", multiply, a, b))

    def general_product(multiply, n, magnitude):
        return _app("Int.zeroLeNonnegative", _app(multiply, n, magnitude))

    def positive_case(multiply, n, hypothesis):
        def motive(p):
            return goal(
                multiply, _app("Int.nonneg", n), _app("Int.nonneg", _positive(p)),
            )

        def more(low, high, _):
            return general_product(
                multiply, n, _positive(_app("Positive.more", low, high)),
            )

        last = [hypothesis]
        last += [
            general_product(multiply, n, _positive(_positive_literal(d)))
            for d in range(2, 8)
        ]
        return lambda p: _positive_induct(motive, last, more, p)

    def magnitude_case(multiply, n, hypothesis):
        def motive(m):
            return goal(multiply, _app("Int.nonneg", n), _app("Int.nonneg", m))

        return lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, motive),
            _app("Int.zeroLeNonnegative", _global("Magnitude.zero")),
            _lambda(_POSITIVE, positive_case(multiply, n, hypothesis)), m,
        )

    def nonnegative_b(multiply, n, hypothesis):
        return _lambda(_MAGNITUDE, lambda m: _lambda(
            _le_zero(_app("Int.nonneg", m)),
            lambda _: magnitude_case(multiply, n, hypothesis)(m),
        ))

    def negative_b(multiply, n):
        def result(m):
            return goal(multiply, _app("Int.nonneg", n), _app("Int.negSucc", m))

        return _lambda(_MAGNITUDE, lambda m: _lambda(
            _le_zero(_app("Int.negSucc", m)),
            lambda empty: _absurd(result(m), empty),
        ))

    def motive_b(multiply, n):
        return _lambda(_INT, lambda value: _pi(
            _le_zero(value), lambda _: goal(multiply, _app("Int.nonneg", n), value),
        ))

    def nonnegative_a(multiply, b):
        return _lambda(_MAGNITUDE, lambda n: _lambda(
            _le_zero(_app("Int.nonneg", n)),
            lambda hypothesis: _lambda(
                _le_zero(b), lambda second: _app(
                    _app(
                        "Int.rec0", motive_b(multiply, n),
                        nonnegative_b(multiply, n, hypothesis),
                        negative_b(multiply, n), b,
                    ),
                    second,
                ),
            ),
        ))

    def negative_a(multiply, b):
        def result(n):
            return goal(multiply, _app("Int.negSucc", n), b)

        return _lambda(_MAGNITUDE, lambda n: _lambda(
            _le_zero(_app("Int.negSucc", n)),
            lambda empty: _lambda(_le_zero(b), lambda _: _absurd(result(n), empty)),
        ))

    def motive_a(multiply, b):
        return _lambda(_INT, lambda value: _pi(
            _le_zero(value), lambda _: _pi(
                _le_zero(b), lambda _: goal(multiply, value, b),
            ),
        ))

    def proof(multiply, a, b):
        return _lambda(_le_zero(a), lambda first: _lambda(
            _le_zero(b), lambda second: _app(
                _app(
                    _app(
                        "Int.rec0", motive_a(multiply, b),
                        nonnegative_a(multiply, b), negative_a(multiply, b), a,
                    ),
                    first,
                ),
                second,
            ),
        ))

    return _theorem(
        "mul_nonneg_for",
        _pi(_MAGNITUDE_PRODUCT, lambda multiply: _pi(
            _INT, lambda a: _pi(_INT, lambda b: _pi(
                _le_zero(a), lambda _: _pi(
                    _le_zero(b), lambda _: goal(multiply, a, b),
                ),
            )),
        )),
        _lambda(_MAGNITUDE_PRODUCT, lambda multiply: _lambda(
            _INT, lambda a: _lambda(_INT, lambda b: proof(multiply, a, b)),
        )),
    )


def _mul_nonneg():
    """The legacy ``mul_nonneg`` at ``Magnitude.mul``."""

    def claim(a, b):
        return _pi(_le_zero(a), lambda _: _pi(
            _le_zero(b), lambda _: _le_zero(_app("Int.mul", a, b)),
        ))

    return _theorem(
        "mul_nonneg",
        _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _le_zero(a), lambda first: _lambda(
                _le_zero(b), lambda second: _app(
                    _app(_app("mul_nonneg_for", _global("Magnitude.mul"), a, b), first),
                    second,
                ),
            ),
        ))),
    )


def _multiplication_declarations():
    return [
        _mul_general_by_definition(),
        _mul_by_definition(),
        _mul_nonneg_for(),
        _mul_nonneg(),
    ]
