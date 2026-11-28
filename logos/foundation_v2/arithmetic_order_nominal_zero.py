"""Zero-bound adapters for the isolated nominal order experiment."""

from .arithmetic import _INT, _app, _arrow, _global, _lambda, _pi, _theorem, _universe
from .arithmetic_compact import (
    _DIGIT, _MAGNITUDE, _POSITIVE, _digit, _int_literal,
    _magnitude_literal, _positive, _positive_induct,
)
from .arithmetic_induction import _eq, _refl, _transport
from .arithmetic_order_nominal import _le, _lt, _next, _nonnegative, _nonneg_intro

_FALSE = _global("logic.False")
_ZERO = _int_literal(0)


def _not(prop):
    return _arrow(prop, _FALSE)


def _neg(m):
    return _app("Int.negSucc", m)


def _pos(m):
    return _app("Int.nonneg", m)


def _succ(m):
    return _app("Magnitude.succ", m)


def _lt_raise():
    def result(a, b):
        return _lt(a, _next(b))

    def proof(a, b, evidence):
        return _app(
            "Int.lt.rec0",
            _lambda(_INT, lambda lo: _lambda(_INT, lambda hi: _lambda(
                _lt(lo, hi), lambda _: result(lo, hi),
            ))),
            _lambda(_INT, lambda lo: _app(
                "Int.lt.prepend", lo, _next(_next(lo)), _app("Int.lt.next", _next(lo)),
            )),
            _lambda(_INT, lambda lo: _lambda(_INT, lambda hi: _lambda(
                _lt(_next(lo), hi), lambda _: _lambda(
                    result(_next(lo), hi), lambda ih: _app("Int.lt.prepend", lo, _next(hi), ih),
                ),
            ))),
            a, b, evidence,
        )

    return _theorem(
        "Int.lt.raiseRight",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_lt(a, b), result(a, b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _lt(a, b), lambda e: proof(a, b, e),
        ))),
    )


def _with_le(identifier, result, same, strict):
    def proof(a, b, evidence):
        return _app(
            "Int.le.rec0",
            _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
                _le(x, y), lambda _: result(x, y),
            ))),
            _lambda(_INT, same),
            _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
                _lt(x, y), lambda proof: strict(x, y, proof),
            ))),
            a, b, evidence,
        )

    return _theorem(
        identifier,
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_le(a, b), result(a, b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _le(a, b), lambda e: proof(a, b, e),
        ))),
    )


def _zero_le_nonnegative():
    def claim(m):
        return _le(_ZERO, _pos(m))

    return _theorem(
        "Int.zeroLeNonnegative",
        _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.induction", _lambda(_MAGNITUDE, claim), _app("Int.le.refl", _ZERO),
            _lambda(_MAGNITUDE, lambda n: _lambda(
                claim(n), lambda at_n: _app("Int.le.raiseRight", _ZERO, _pos(n), at_n),
            )),
            m,
        )),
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


def _negative_step():
    def claim(m):
        return _eq(_INT, _next(_neg(_succ(m))), _neg(m))

    return _theorem(
        "Int.negSuccStep", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim),
            _refl(_INT, _int_literal(-1)),
            _lambda(_POSITIVE, lambda p: _transport(
                _MAGNITUDE, _app("Positive.pred", _app("Positive.succ", p)), _positive(p),
                _app("Positive.predSucc", p),
                lambda n: _eq(
                    _INT, _neg(_app("Positive.pred", _app("Positive.succ", p))), _neg(n),
                ),
                _refl(_INT, _neg(_app("Positive.pred", _app("Positive.succ", p)))),
            )),
            m,
        )),
    )


def _negative_lt_zero():
    def claim(m):
        return _lt(_neg(m), _ZERO)

    def step(n, lt):
        return _app(
            "Int.lt.prepend", _neg(_succ(n)), _ZERO,
            _transport(
                _INT, _neg(n), _next(_neg(_succ(n))),
                _app("eq_symm", _next(_neg(_succ(n))), _neg(n), _app("Int.negSuccStep", n)),
                lambda l: _lt(l, _ZERO), lt,
            ),
        )

    return _theorem(
        "Int.negSuccLtZero",
        _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.induction", _lambda(_MAGNITUDE, claim),
            _app("Int.lt.next", _int_literal(-1)),
            _lambda(_MAGNITUDE, lambda n: _lambda(claim(n), lambda at_n: step(n, at_n))),
            m,
        )),
    )


def _no_negative_nonnegative():
    def sign(x):
        return _app("Int.isNonnegative", x)

    def claim(m):
        return _not(_nonnegative(_neg(m)))

    return _theorem(
        "Int.noNegativeNonnegative", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _lambda(_nonnegative(_neg(m)), lambda witness: _app(
            "Int.nonnegative.rec0",
            _lambda(_INT, lambda x: _lambda(_nonnegative(x), lambda _: sign(x))),
            _lambda(_MAGNITUDE, lambda _: _global("Int.sign.true.intro")),
            _neg(m), witness,
        ))),
    )


def _not_lt_zero_is_nonnegative():
    from .arithmetic import _inductive
    from .arithmetic_compact import _curried_definition

    return [
        _inductive("Int.sign.true", [("Int.sign.true.intro", (), ())]),
        _curried_definition(
            "Int.isNonnegative", (_INT,), _universe(), lambda x: _app(
                "Int.rec1", _lambda(_INT, lambda _: _universe()),
                _lambda(_MAGNITUDE, lambda _: _global("Int.sign.true")),
                _lambda(_MAGNITUDE, lambda _: _FALSE), x,
            ),
        ),
        _no_negative_nonnegative(),
    ]


def _nominal_zero_declarations():
    return [
        _lt_raise(),
        _with_le(
            "Int.le.raiseRight", lambda a, b: _le(a, _next(b)),
            lambda a: _app("Int.le.strict", a, _next(a), _app("Int.lt.next", a)),
            lambda a, b, h: _app("Int.le.strict", a, _next(b), _app("Int.lt.raiseRight", a, b, h)),
        ),
        _with_le(
            "Int.le.preservesNonnegative", lambda a, b: _arrow(_nonnegative(a), _nonnegative(b)),
            lambda a: _lambda(_nonnegative(a), lambda h: h),
            lambda a, b, h: _app("Int.lt.preservesNonnegative", a, b, h),
        ),
        _zero_le_nonnegative(),
        _positive_pred_succ(),
        _negative_step(),
        _negative_lt_zero(),
        *_not_lt_zero_is_nonnegative(),
    ]


def _zero_nonnegative_evidence():
    return _nonneg_intro(_magnitude_literal(0))


def _zero_le_nonnegative_evidence(i, h):
    return _app("Int.le.preservesNonnegative", _ZERO, i, h, _zero_nonnegative_evidence())


def _sign_cases(identifier, motive, nonnegative, negative):
    return _theorem(
        identifier, _pi(_INT, motive),
        _lambda(_INT, lambda i: _app(
            "Int.rec0", _lambda(_INT, motive), _lambda(_MAGNITUDE, nonnegative),
            _lambda(_MAGNITUDE, negative), i,
        )),
    )


def _from_false(result, proof):
    return _app("logic.False.elim.0", _lambda(_FALSE, lambda _: result), proof)


def _zero_adapters():
    def left(i):
        return _not(_lt(i, _ZERO))

    def right(i):
        return _le(_ZERO, i)

    return [
        _sign_cases(
            "not_lt_zero_le", lambda i: _arrow(left(i), right(i)),
            lambda m: _lambda(left(_pos(m)), lambda _: _app("Int.zeroLeNonnegative", m)),
            lambda m: _lambda(left(_neg(m)), lambda refute: _from_false(
                right(_neg(m)), _app(refute, _app("Int.negSuccLtZero", m)),
            )),
        ),
        _sign_cases(
            "zero_le_not_lt", lambda i: _arrow(right(i), left(i)),
            lambda m: _lambda(right(_pos(m)), lambda _: _lambda(
                _lt(_pos(m), _ZERO), lambda witness: _app(
                    "Int.noPositiveLtZero", m, witness,
                ),
            )),
            lambda m: _lambda(right(_neg(m)), lambda h: _from_false(
                left(_neg(m)), _app("Int.noNegativeNonnegative", m, _zero_le_nonnegative_evidence(_neg(m), h)),
            )),
        ),
        _theorem(
            "zero_le_add_one", _pi(_INT, lambda i: _arrow(
                right(i), _le(_ZERO, _app("Int.add", i, _int_literal(1))),
            )),
            _lambda(_INT, lambda i: _app("Int.le.raiseRight", _ZERO, i)),
        ),
    ]


def _no_positive_lt_zero():
    # Lt i zero with nonnegative i would imply a positive path can return
    # to zero. The strict terminal constructor then has an impossible index.
    def claim(a, b):
        return _arrow(_nonnegative(a), _not(_eq(_INT, b, _ZERO)))

    def no_successor_zero(a, at_a):
        return _app("Int.noNonnegativeStepIsZero", a, at_a)

    def step(lo, hi, ih):
        return _lambda(_nonnegative(lo), lambda present: _app(
            ih, _app("Int.nonnegativeStep", lo, present),
        ))

    helper = _theorem(
        "Int.lt.nonnegativeCannotReachZero",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_lt(a, b), claim(a, b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(_lt(a, b), lambda evidence: _app(
            "Int.lt.rec0",
            _lambda(_INT, lambda lo: _lambda(_INT, lambda hi: _lambda(_lt(lo, hi), lambda _: claim(lo, hi)))),
            _lambda(_INT, lambda lo: _lambda(_nonnegative(lo), lambda witness: no_successor_zero(lo, witness))),
            _lambda(_INT, lambda lo: _lambda(_INT, lambda hi: _lambda(
                _lt(_next(lo), hi), lambda _: _lambda(claim(_next(lo), hi), lambda ih: step(lo, hi, ih)),
            ))),
            a, b, evidence,
        )))),
    )
    result = _theorem(
        "Int.noPositiveLtZero",
        _pi(_MAGNITUDE, lambda m: _not(_lt(_pos(m), _ZERO))),
        _lambda(_MAGNITUDE, lambda m: _lambda(_lt(_pos(m), _ZERO), lambda evidence: _app(
            "Int.lt.nonnegativeCannotReachZero", _pos(m), _ZERO, evidence, _nonneg_intro(m), _refl(_INT, _ZERO),
        ))),
    )
    return [helper, result]


def _no_nonnegative_step_is_zero():
    from .arithmetic import _inductive
    from .arithmetic_compact import _curried_definition

    good = _global("Int.nonzero.true")

    def classify(i):
        return _app("Int.isNonzero", i)

    def positive_successor(m):
        return _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, lambda n: classify(_next(_pos(n)))),
            _global("Int.nonzero.true.intro"), _lambda(_POSITIVE, lambda _: _global("Int.nonzero.true.intro")), m,
        )

    def claim(i):
        return _not(_eq(_INT, _next(i), _ZERO))

    classification = _curried_definition(
        "Int.isNonzero", (_INT,), _universe(), lambda i: _app(
            "Int.rec1", _lambda(_INT, lambda _: _universe()),
            _lambda(_MAGNITUDE, lambda n: _app(
                "Magnitude.rec1", _lambda(_MAGNITUDE, lambda _: _universe()),
                _FALSE, _lambda(_POSITIVE, lambda _: good), n,
            )),
            _lambda(_MAGNITUDE, lambda _: good), i,
        ),
    )
    return [
        _inductive("Int.nonzero.true", [("Int.nonzero.true.intro", (), ())]),
        classification,
        _theorem(
            "Int.noNonnegativeStepIsZero",
            _pi(_INT, lambda i: _arrow(_nonnegative(i), claim(i))),
            _lambda(_INT, lambda i: _lambda(_nonnegative(i), lambda present: _app(
                "Int.nonnegative.rec0",
                _lambda(_INT, lambda x: _lambda(_nonnegative(x), lambda _: claim(x))),
                _lambda(_MAGNITUDE, lambda m: _lambda(_eq(_INT, _next(_pos(m)), _ZERO), lambda equality: _transport(
                    _INT, _next(_pos(m)), _ZERO, equality, classify, positive_successor(m),
                ))),
                i, present,
            ))),
        ),
    ]


def _signed_induction():
    predicate = _arrow(_INT, _universe())

    def step_type(p):
        return _pi(_INT, lambda i: _arrow(
            _le(_ZERO, i), _arrow(_app(p, i), _app(p, _app("Int.add", i, _int_literal(1)))),
        ))

    def goal(p, i):
        return _arrow(_le(_ZERO, i), _app(p, i))

    def proof(p, base, step):
        def nonnegative(m):
            return _lambda(_le(_ZERO, _pos(m)), lambda _: _app(
                "Magnitude.induction", _lambda(_MAGNITUDE, lambda n: _app(p, _pos(n))), base,
                _lambda(_MAGNITUDE, lambda n: _lambda(_app(p, _pos(n)), lambda at_n: _app(
                    step, _pos(n), _app("Int.zeroLeNonnegative", n), at_n,
                ))),
                m,
            ))

        def negative(m):
            return _lambda(_le(_ZERO, _neg(m)), lambda h: _from_false(
                _app(p, _neg(m)),
                _app("Int.noNegativeNonnegative", m, _zero_le_nonnegative_evidence(_neg(m), h)),
            ))

        return _lambda(_INT, lambda i: _app(
            "Int.rec0", _lambda(_INT, lambda x: goal(p, x)),
            _lambda(_MAGNITUDE, nonnegative), _lambda(_MAGNITUDE, negative), i,
        ))

    return _theorem(
        "Int.inductFromZero",
        _pi(predicate, lambda p: _arrow(
            _app(p, _ZERO), _arrow(step_type(p), _pi(_INT, lambda i: goal(p, i))),
        )),
        _lambda(predicate, lambda p: _lambda(_app(p, _ZERO), lambda base: _lambda(
            step_type(p), lambda step: proof(p, base, step),
        ))),
    )


def _nominal_path_declarations():
    return [
        *_nominal_zero_declarations(), *_no_nonnegative_step_is_zero(),
        *_no_positive_lt_zero(), *_zero_adapters(), _signed_induction(),
    ]
