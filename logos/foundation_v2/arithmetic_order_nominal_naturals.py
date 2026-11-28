"""Compare the nominal order with structural natural order on nonnegative integers."""

from .arithmetic import _NAT, _ZERO, _app, _arrow, _global, _lambda, _pi, _succ, _theorem
from .arithmetic_induction import _from_nat
from .arithmetic_least import _below, _nat_induct
from .arithmetic_order import _EMPTY, _TT, _UNIT, _absurd
from .arithmetic_order_nominal import _lt
from .arithmetic_order_nominal_zero import _pos

_FALSE = _global("logic.False")


def _natural_int(n):
    return _pos(_from_nat(n))


def _nominal(a, b):
    return _lt(_natural_int(a), _natural_int(b))


def _zero_numeral_lt_succ():
    def claim(b):
        return _nominal(_ZERO, _succ(b))

    return _theorem(
        "Int.zeroLtNaturalSucc", _pi(_NAT, claim),
        _lambda(_NAT, lambda b: _nat_induct(
            claim,
            _app("Int.lt.next", _natural_int(_ZERO)),
            lambda n, ih: _app("Int.lt.raiseRight", _natural_int(_ZERO), _natural_int(_succ(n)), ih),
            b,
        )),
    )


def _order_on_numerals(*, to_natural):
    source, target = (_nominal, _below) if to_natural else (_below, _nominal)

    def statement(a, b):
        return _arrow(source(a, b), target(a, b))

    def motive(a):
        return _pi(_NAT, lambda b: statement(a, b))

    def at_zero(a):
        if not to_natural:
            return _lambda(_EMPTY, lambda bad: _absurd(_nominal(a, _ZERO), bad))
        return _lambda(_nominal(a, _ZERO), lambda hypothesis: _app(
            "logic.False.elim.0", _lambda(_FALSE, lambda _: _EMPTY),
            _app("Int.noPositiveLtZero", _from_nat(a), hypothesis),
        ))

    def base(b):
        def next_case(n):
            if to_natural:
                return _lambda(_nominal(_ZERO, _succ(n)), lambda _: _TT)
            return _lambda(_UNIT, lambda _: _app("Int.zeroLtNaturalSucc", n))

        return _nat_induct(
            lambda m: statement(_ZERO, m), at_zero(_ZERO),
            lambda n, _: next_case(n), b,
        )

    def step(a, ih):
        def next_case(b):
            if to_natural:
                return _lambda(_nominal(_succ(a), _succ(b)), lambda evidence: _app(
                    ih, b, _app("Int.le.beforeSuccessor", _natural_int(a), _natural_int(b), _app(
                        "Int.lt.cutRightNonnegative", _natural_int(_succ(a)), _from_nat(b),
                        evidence, _app("Int.nonnegative.intro", _from_nat(_succ(a))),
                    )),
                ))
            return _lambda(_below(a, b), lambda evidence: _app(
                "Int.lt.shiftBoth", _natural_int(a), _natural_int(b), _app(ih, b, evidence),
            ))

        return _lambda(_NAT, lambda b: _nat_induct(
            lambda m: statement(_succ(a), m), at_zero(_succ(a)),
            lambda m, _: next_case(m), b,
        ))

    return _theorem(
        "Int.lt.toNaturalNumerals" if to_natural else "Int.lt.fromNaturalNumerals",
        _pi(_NAT, motive),
        _lambda(_NAT, lambda a: _nat_induct(motive, _lambda(_NAT, base), step, a)),
    )


def _nonnegative_cut():
    from .arithmetic import _INT
    from .arithmetic_compact import _MAGNITUDE, _POSITIVE, _magnitude_literal, _positive
    from .arithmetic_induction import _eq, _refl, _transport
    from .arithmetic_order_nominal import _le, _next, _nonnegative

    def pred(i):
        return _app("Int.pred", i)

    def pred_result(m):
        return _eq(_INT, pred(_next(_pos(m))), _pos(m))

    def pos_step(p):
        original = _positive(p)
        before = _app("Positive.pred", _app("Positive.succ", p))
        return _transport(
            _MAGNITUDE, before, original, _app("Positive.predSucc", p),
            lambda m: _eq(_INT, _pos(before), _pos(m)), _refl(_INT, _pos(before)),
        )

    pred_law = _theorem(
        "Int.predSuccNonnegative", _pi(_MAGNITUDE, pred_result),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, pred_result), _refl(_INT, _pos(_magnitude_literal(0))),
            _lambda(_POSITIVE, pos_step), m,
        )),
    )

    def result(a, b):
        return _arrow(_nonnegative(a), _le(a, pred(b)))

    def base(a):
        return _lambda(_nonnegative(a), lambda sign: _app(
            "Int.nonnegative.rec0", _lambda(_INT, lambda i: _lambda(
                _nonnegative(i), lambda _: _le(i, pred(_next(i))),
            )),
            _lambda(_MAGNITUDE, lambda m: _transport(
                _INT, _pos(m), pred(_next(_pos(m))),
                _app("eq_symm", pred(_next(_pos(m))), _pos(m), _app("Int.predSuccNonnegative", m)),
                lambda bound: _le(_pos(m), bound), _app("Int.le.refl", _pos(m)),
            )),
            a, sign,
        ))

    def step(a, b, ih):
        return _lambda(_nonnegative(a), lambda sign: _app(
            "Int.le.strict", a, pred(b),
            _app("Int.le.beforeSuccessor", a, pred(b), _app(ih, _app("Int.nonnegativeStep", a, sign))),
        ))

    lower = _theorem(
        "Int.lt.lowerUpperNonnegative",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_lt(a, b), result(a, b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(_lt(a, b), lambda evidence: _app(
            "Int.lt.rec0",
            _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(_lt(x, y), lambda _: result(x, y)))),
            _lambda(_INT, base),
            _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
                _lt(_next(x), y), lambda _: _lambda(result(_next(x), y), lambda ih: step(x, y, ih)),
            ))),
            a, b, evidence,
        )))),
    )

    def cut(a, m, comparison, sign):
        b = _pos(m)
        return _transport(
            _INT, pred(_next(b)), b, _app("Int.predSuccNonnegative", m),
            lambda bound: _le(a, bound),
            _app("Int.lt.lowerUpperNonnegative", a, _next(b), comparison, sign),
        )

    cut_law = _theorem(
        "Int.lt.cutRightNonnegative",
        _pi(_INT, lambda a: _pi(_MAGNITUDE, lambda m: _arrow(_lt(a, _next(_pos(m))), _arrow(
            _nonnegative(a), _le(a, _pos(m)),
        )))),
        _lambda(_INT, lambda a: _lambda(_MAGNITUDE, lambda m: _lambda(
            _lt(a, _next(_pos(m))), lambda evidence: _lambda(_nonnegative(a), lambda sign: cut(a, m, evidence, sign)),
        ))),
    )
    return [pred_law, lower, cut_law]


def _nominal_natural_order_declarations():
    return [
        _zero_numeral_lt_succ(), *_nonnegative_cut(),
        _order_on_numerals(to_natural=True), _order_on_numerals(to_natural=False),
    ]


def _negative_natural(n):
    return _app("Int.negSucc", _from_nat(n))


def _negative_order(a, b):
    return _lt(_negative_natural(a), _negative_natural(b))


def _reverse_nat(a, b):
    return _below(b, a)


def _negative_shift_endpoints():
    from .arithmetic import _INT
    from .arithmetic_induction import _transport
    from .arithmetic_order_nominal import _next

    def shifted(n):
        return _next(_negative_natural(_succ(n)))

    def source(a, b):
        return _lt(shifted(a), shifted(b))

    def proof(a, b, evidence):
        left, right = _negative_natural(a), _negative_natural(b)
        return _transport(
            _INT, shifted(b), right, _app("Int.negSuccStep", _from_nat(b)),
            lambda upper: _lt(left, upper),
            _transport(
                _INT, shifted(a), left, _app("Int.negSuccStep", _from_nat(a)),
                lambda lower: _lt(lower, shifted(b)), evidence,
            ),
        )

    return _theorem(
        "Int.lt.negativeShiftEndpoints",
        _pi(_NAT, lambda a: _pi(_NAT, lambda b: _arrow(source(a, b), _negative_order(a, b)))),
        _lambda(_NAT, lambda a: _lambda(_NAT, lambda b: _lambda(
            source(a, b), lambda evidence: proof(a, b, evidence),
        ))),
    )


def _minus_one_is_largest_negative():
    from .arithmetic_compact import _int_literal
    from .arithmetic_order_nominal_zero import _zero_le_nonnegative_evidence

    minus_one = _int_literal(-1)

    def reject(b):
        q = _negative_natural(b)
        return _lambda(_lt(minus_one, q), lambda evidence: _app(
            "Int.noNegativeNonnegative", _from_nat(b),
            _zero_le_nonnegative_evidence(q, _app("Int.lt.cutLeft", minus_one, q, evidence)),
        ))

    return _theorem(
        "Int.noMinusOneLtNegativeNumeral",
        _pi(_NAT, lambda b: _arrow(_negative_order(_ZERO, b), _FALSE)),
        _lambda(_NAT, reject),
    )


def _negative_to_natural():
    def statement(a, b):
        return _arrow(_negative_order(a, b), _reverse_nat(a, b))

    def motive(a):
        return _pi(_NAT, lambda b: statement(a, b))

    def base(b):
        return _lambda(_negative_order(_ZERO, b), lambda evidence: _app(
            "logic.False.elim.0", _lambda(_FALSE, lambda _: _EMPTY),
            _app("Int.noMinusOneLtNegativeNumeral", b, evidence),
        ))

    def step(a, ih):
        def next_case(b):
            return _lambda(_negative_order(_succ(a), _succ(b)), lambda evidence: _app(
                ih, b, _app("Int.lt.negativeShiftEndpoints", a, b, _app(
                    "Int.lt.shiftBoth", _negative_natural(_succ(a)), _negative_natural(_succ(b)), evidence,
                )),
            ))

        return _lambda(_NAT, lambda b: _nat_induct(
            lambda n: statement(_succ(a), n),
            _lambda(_negative_order(_succ(a), _ZERO), lambda _: _TT),
            lambda m, _: next_case(m), b,
        ))

    return _theorem(
        "Int.lt.toNegativeNumerals",
        _pi(_NAT, motive),
        _lambda(_NAT, lambda a: _nat_induct(motive, _lambda(_NAT, base), step, a)),
    )


def _negative_from_natural():
    from .arithmetic_order_nominal import _nonneg_intro

    return _theorem(
        "Int.lt.fromNegativeNumerals",
        _pi(_NAT, lambda a: _pi(_NAT, lambda b: _arrow(_reverse_nat(a, b), _negative_order(a, b)))),
        _lambda(_NAT, lambda a: _lambda(_NAT, lambda b: _lambda(
            _reverse_nat(a, b), lambda comparison: _app(
                "Int.lt.reverseNonnegative", _natural_int(b), _natural_int(a),
                _app("Int.lt.fromNaturalNumerals", b, a, comparison), _nonneg_intro(_from_nat(b)),
            ),
        ))),
    )


def _nominal_negative_natural_order_declarations():
    return [
        _negative_shift_endpoints(), _minus_one_is_largest_negative(),
        _negative_to_natural(), _negative_from_natural(),
    ]


def _signed_mixed_cases():
    from .arithmetic import _INT
    from .arithmetic_induction import _transport
    from .arithmetic_order_nominal import _next, _nonneg_intro

    def mixed(a, b):
        return _lt(_negative_natural(a), _natural_int(b))

    def step(i, ih):
        a, lower = _negative_natural(i), _negative_natural(_succ(i))
        moved = _transport(
            _INT, a, _next(lower), _app("eq_symm", _next(lower), a, _app("Int.negSuccStep", _from_nat(i))),
            lambda lo: _lt(lo, _natural_int(_ZERO)), ih,
        )
        return _app("Int.lt.prepend", lower, _natural_int(_ZERO), moved)

    def witness(a, b):
        below_zero = _nat_induct(
            lambda n: mixed(n, _ZERO), _app("Int.lt.next", _negative_natural(_ZERO)), step, a,
        )
        return _nat_induct(
            lambda n: mixed(a, n), below_zero,
            lambda n, ih: _app("Int.lt.raiseRight", _negative_natural(a), _natural_int(n), ih),
            b,
        )

    def impossible(a, b):
        return _lt(_natural_int(a), _negative_natural(b))

    def reject(a, b, evidence):
        return _app(
            "Int.noNegativeNonnegative", _from_nat(b),
            _app(
                "Int.lt.preservesNonnegative", _natural_int(a), _negative_natural(b),
                evidence, _nonneg_intro(_from_nat(a)),
            ),
        )

    return [
        _theorem(
            "Int.negativeNumeralLtNonnegative", _pi(_NAT, lambda a: _pi(_NAT, lambda b: mixed(a, b))),
            _lambda(_NAT, lambda a: _lambda(_NAT, lambda b: witness(a, b))),
        ),
        _theorem(
            "Int.noNonnegativeLtNegativeNumeral",
            _pi(_NAT, lambda a: _pi(_NAT, lambda b: _arrow(impossible(a, b), _FALSE))),
            _lambda(_NAT, lambda a: _lambda(_NAT, lambda b: _lambda(
                impossible(a, b), lambda proof: reject(a, b, proof),
            ))),
        ),
    ]


def _signed_order_direction(*, to_structural):
    from .arithmetic_numeral import _SIGNED, _image, _negative, _nonnegative, _signed_lt

    def nominal(a, b):
        return _lt(_image(a), _image(b))

    source, target = (nominal, _signed_lt) if to_structural else (_signed_lt, nominal)

    def claim(a, b):
        return _arrow(source(a, b), target(a, b))

    def mixed(a, b, positive_first):
        if to_structural:
            if positive_first:
                return _lambda(nominal(_nonnegative(a), _negative(b)), lambda impossible: _app(
                    "logic.False.elim.0", _lambda(_FALSE, lambda _: _EMPTY),
                    _app("Int.noNonnegativeLtNegativeNumeral", a, b, impossible),
                ))
            return _lambda(nominal(_negative(a), _nonnegative(b)), lambda _: _TT)
        if positive_first:
            return _lambda(_EMPTY, lambda bad: _absurd(nominal(_nonnegative(a), _negative(b)), bad))
        return _lambda(_UNIT, lambda _: _app("Int.negativeNumeralLtNonnegative", a, b))

    def method(a, position, positive):
        direction = "to" if to_structural else "from"
        return _lambda(_SIGNED, lambda b: _app(
            "SignedNumeral.rec0", _lambda(_SIGNED, lambda other: claim(position, other)),
            _lambda(_NAT, lambda y: (
                _app(f"Int.lt.{direction}NaturalNumerals", a, y) if positive else mixed(a, y, False)
            )),
            _lambda(_NAT, lambda y: (
                mixed(a, y, True) if positive else _app(f"Int.lt.{direction}NegativeNumerals", a, y)
            )),
            b,
        ))

    def motive(a):
        return _pi(_SIGNED, lambda b: claim(a, b))

    return _theorem(
        "Int.lt.toSignedNumeral" if to_structural else "Int.lt.fromSignedNumeral",
        _pi(_SIGNED, motive),
        _lambda(_SIGNED, lambda a: _app(
            "SignedNumeral.rec0", _lambda(_SIGNED, motive),
            _lambda(_NAT, lambda n: method(n, _nonnegative(n), True)),
            _lambda(_NAT, lambda n: method(n, _negative(n), False)),
            a,
        )),
    )


def _nominal_signed_numeral_order_declarations():
    return [*_signed_mixed_cases(), _signed_order_direction(to_structural=True), _signed_order_direction(to_structural=False)]


def _nominal_weak_from_signed():
    from .arithmetic_induction import _eq, _transport
    from .arithmetic_numeral import _SIGNED, _image, _signed_le, _signed_lt
    from .arithmetic_order_nominal import _le
    from .arithmetic_order_nominal_trichotomy import _cases

    def nominal(a, b):
        return _le(_image(a), _image(b))

    def proof(a, b):
        x, y = _image(a), _image(b)
        code_eq, code_lt = _eq(_SIGNED, a, b), _signed_lt(a, b)

        def introduce_equal(eq):
            return _transport(
                _SIGNED, a, b, eq, lambda other: nominal(a, other), _app("Int.le.refl", x),
            )

        return _lambda(_signed_le(a, b), lambda evidence: _cases(
            code_eq, code_lt, nominal(a, b), introduce_equal,
            lambda before: _app("Int.le.strict", x, y, _app("Int.lt.fromSignedNumeral", a, b, before)),
            evidence,
        ))

    return _theorem(
        "Int.le.fromSignedNumeral",
        _pi(_SIGNED, lambda a: _pi(_SIGNED, lambda b: _arrow(_signed_le(a, b), nominal(a, b)))),
        _lambda(_SIGNED, lambda a: _lambda(_SIGNED, lambda b: proof(a, b))),
    )


def _nominal_weak_reflection():
    from .arithmetic import _INT
    from .arithmetic_induction import _eq
    from .arithmetic_numeral import _SIGNED, _image, _signed_le, _signed_lt
    from .arithmetic_order_nominal import _le
    from .arithmetic_order_nominal_trichotomy import _cases, _left, _right

    def compact_eq(a, b):
        return _eq(_INT, _image(a), _image(b))

    def strict(a, b):
        return _lt(_image(a), _image(b))

    def weak(a, b):
        return _le(_image(a), _image(b))

    def universal(claim):
        return _pi(_SIGNED, lambda a: _pi(_SIGNED, lambda b: claim(a, b)))

    equality_reflection = universal(lambda a, b: _arrow(compact_eq(a, b), _eq(_SIGNED, a, b)))
    strict_reflection = universal(lambda a, b: _arrow(strict(a, b), _signed_lt(a, b)))

    def proof(equality, order, a, b, evidence):
        same = _eq(_SIGNED, a, b)
        lower = _signed_lt(a, b)
        return _cases(
            compact_eq(a, b), strict(a, b), _signed_le(a, b),
            lambda eq: _left(same, lower, _app(equality, a, b, eq)),
            lambda before: _right(same, lower, _app(order, a, b, before)),
            _app("Int.le.toCases", _image(a), _image(b), evidence),
        )

    return _theorem(
        "Int.le.reflectSignedNumeral",
        _arrow(equality_reflection, _arrow(strict_reflection, universal(lambda a, b: _arrow(
            weak(a, b), _signed_le(a, b),
        )))),
        _lambda(equality_reflection, lambda equality: _lambda(strict_reflection, lambda order: _lambda(
            _SIGNED, lambda a: _lambda(_SIGNED, lambda b: _lambda(
                weak(a, b), lambda evidence: proof(equality, order, a, b, evidence),
            )),
        ))),
    )


def _nominal_signed_numeral_weak_order_declarations():
    return [_nominal_weak_from_signed(), _nominal_weak_reflection(), _weak_numeral_bound(), _finite_natural_cover()]


def _weak_numeral_bound():
    from .arithmetic_order_nominal import _le

    def weak(a, b):
        return _le(_natural_int(a), _natural_int(b))

    def proof(a, b, bound):
        return _app("Int.lt.toNaturalNumerals", a, _succ(b), _app(
            "Int.le.ltSuccessor", _natural_int(a), _natural_int(b), bound,
        ))

    return _theorem(
        "Int.le.toNaturalQuotientBound",
        _pi(_NAT, lambda a: _pi(_NAT, lambda b: _arrow(weak(a, b), _below(a, _succ(b))))),
        _lambda(_NAT, lambda a: _lambda(_NAT, lambda b: _lambda(
            weak(a, b), lambda bound: proof(a, b, bound),
        ))),
    )


def _finite_natural_cover():
    from .arithmetic import _INT, _universe
    from .arithmetic_induction import _eq, _transport
    from .arithmetic_order_nominal import _le

    predicates = _arrow(_INT, _universe())
    exists, and_ = "logic.Exists.0.0", "logic.And.0.0"

    def numeral_equation(value, index):
        return _eq(_INT, _natural_int(index), value)

    def representation(value):
        return _app(exists, _NAT, _lambda(_NAT, lambda index: numeral_equation(value, index)))

    def recovers(p):
        return _pi(_INT, lambda i: _arrow(_app(p, i), representation(i)))

    def bounded(p, upper):
        return _pi(_INT, lambda i: _arrow(_app(p, i), _le(i, _natural_int(upper))))

    def evidence_body(p, bound, n):
        return _app(and_, _below(n, _succ(bound)), _app(p, _natural_int(n)))

    def finite_witness(p, bound):
        return _app(exists, _NAT, _lambda(_NAT, lambda n: evidence_body(p, bound, n)))

    def proof(p, bound, recover, bound_proof, value, membership):
        def make_witness(n, equality):
            to_cover = _transport(
                _INT, _natural_int(n), value, equality,
                lambda i: _arrow(
                    _app(p, i), _arrow(_le(i, _natural_int(bound)), _app(and_, _below(n, _succ(bound)), _app(p, _natural_int(n)))),
                ),
                _lambda(_app(p, _natural_int(n)), lambda at_n: _lambda(
                    _le(_natural_int(n), _natural_int(bound)), lambda upper: _app(
                        f"{and_}.intro", _below(n, _succ(bound)), _app(p, _natural_int(n)),
                        _app("Int.le.toNaturalQuotientBound", n, bound, upper), at_n,
                    ),
                )),
            )
            return _app(
                f"{exists}.intro", _NAT, _lambda(_NAT, lambda i: evidence_body(p, bound, i)), n,
                _app(to_cover, membership, _app(bound_proof, value, membership)),
            )

        return _app(
            f"{exists}.elim.0", _NAT, _lambda(_NAT, lambda n: numeral_equation(value, n)),
            _lambda(representation(value), lambda _: finite_witness(p, bound)),
            _lambda(_NAT, lambda n: _lambda(numeral_equation(value, n), lambda eq: make_witness(n, eq))),
            _app(recover, value, membership),
        )

    def bind(make, method):
        return make(predicates, lambda p: make(_NAT, lambda bound: make(
            recovers(p), lambda recover: make(bounded(p, bound), lambda upper: make(
                _INT, lambda value: make(
                    _app(p, value), lambda member: method(p, bound, recover, upper, value, member),
                ),
            )),
        )))

    return _theorem(
        "Int.naturalFiniteCover",
        bind(_pi, lambda p, bound, recover, upper, value, member: finite_witness(p, bound)),
        bind(_lambda, proof),
    )
