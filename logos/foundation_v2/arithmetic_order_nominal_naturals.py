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
                    ih, b, _app("Int.lt.unshiftBoth", _natural_int(a), _natural_int(b), evidence),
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


def _nominal_natural_order_declarations():
    return [_zero_numeral_lt_succ(), _order_on_numerals(to_natural=True), _order_on_numerals(to_natural=False)]


def _negative_natural(n):
    return _app("Int.negSucc", _from_nat(n))


def _negative_order(a, b):
    return _lt(_negative_natural(a), _negative_natural(b))


def _reverse_nat(a, b):
    return _below(b, a)


def _move_negative_endpoints():
    from .arithmetic import _INT
    from .arithmetic_induction import _transport
    from .arithmetic_order_nominal import _next

    def side(a, b, shifted):
        left, right = _negative_natural(a), _negative_natural(b)
        if shifted:
            return _lt(_next(_negative_natural(_succ(a))), _next(_negative_natural(_succ(b))))
        return _lt(left, right)

    def direction(to_smaller):
        def proof(a, b, evidence):
            left, right = _negative_natural(a), _negative_natural(b)
            larger_left = _next(_negative_natural(_succ(a)))
            larger_right = _next(_negative_natural(_succ(b)))
            at_left = _app("Int.negSuccStep", _from_nat(a))
            at_right = _app("Int.negSuccStep", _from_nat(b))
            if not to_smaller:
                at_left = _app("eq_symm", larger_left, left, at_left)
                at_right = _app("eq_symm", larger_right, right, at_right)
                left, larger_left = larger_left, left
                right, larger_right = larger_right, right
            return _transport(
                _INT, larger_right, right, at_right, lambda upper: _lt(left, upper),
                _transport(_INT, larger_left, left, at_left, lambda lower: _lt(lower, larger_right), evidence),
            )

        identifier = "Int.lt.negativeShiftEndpoints" if to_smaller else "Int.lt.negativeUnshiftEndpoints"
        return _theorem(
            identifier, _pi(_NAT, lambda a: _pi(_NAT, lambda b: _arrow(
                side(a, b, to_smaller), side(a, b, not to_smaller),
            ))),
            _lambda(_NAT, lambda a: _lambda(_NAT, lambda b: _lambda(
                side(a, b, to_smaller), lambda evidence: proof(a, b, evidence),
            ))),
        )

    return [direction(True), direction(False)]


def _negative_zero_bound():
    from .arithmetic import _INT
    from .arithmetic_compact import _int_literal
    from .arithmetic_induction import _transport
    from .arithmetic_order_nominal import _next
    from .arithmetic_order_nominal_zero import _zero_le_nonnegative_evidence

    minus_one = _int_literal(-1)

    def reject(b):
        q = _negative_natural(b)
        return _lambda(_lt(minus_one, q), lambda evidence: _app(
            "Int.noNegativeNonnegative", _from_nat(b),
            _zero_le_nonnegative_evidence(q, _app("lt_succ_le", minus_one, q, evidence)),
        ))

    def below_minus_one(a):
        return _negative_order(_succ(a), _ZERO)

    def step(a, ih):
        before = _negative_natural(_succ(a))
        lower = _negative_natural(_succ(_succ(a)))
        path = _app("Int.negSuccStep", _from_nat(_succ(a)))
        moved = _transport(
            _INT, before, _next(lower), _app("eq_symm", _next(lower), before, path),
            lambda lo: _lt(lo, minus_one), ih,
        )
        return _app("Int.lt.prepend", lower, minus_one, moved)

    def witness(a):
        return _nat_induct(
            below_minus_one, _app("Int.lt.next", _negative_natural(_succ(_ZERO))), step, a,
        )

    return [
        _theorem(
            "Int.noMinusOneLtNegativeNumeral",
            _pi(_NAT, lambda b: _arrow(_negative_order(_ZERO, b), _FALSE)),
            _lambda(_NAT, reject),
        ),
        _theorem(
            "Int.negativeNumeralLtMinusOne", _pi(_NAT, lambda a: _negative_order(_succ(a), _ZERO)),
            _lambda(_NAT, witness),
        ),
    ]


def _order_on_negative_numerals(*, to_natural):
    source, target = (_negative_order, _reverse_nat) if to_natural else (_reverse_nat, _negative_order)

    def statement(a, b):
        return _arrow(source(a, b), target(a, b))

    def motive(a):
        return _pi(_NAT, lambda b: statement(a, b))

    def base(b):
        if not to_natural:
            return _lambda(_EMPTY, lambda bad: _absurd(_negative_order(_ZERO, b), bad))
        return _lambda(_negative_order(_ZERO, b), lambda evidence: _app(
            "logic.False.elim.0", _lambda(_FALSE, lambda _: _EMPTY),
            _app("Int.noMinusOneLtNegativeNumeral", b, evidence),
        ))

    def step(a, ih):
        def next_case(b):
            if to_natural:
                return _lambda(_negative_order(_succ(a), _succ(b)), lambda evidence: _app(
                    ih, b, _app("Int.lt.negativeShiftEndpoints", a, b, _app(
                        "Int.lt.shiftBoth", _negative_natural(_succ(a)), _negative_natural(_succ(b)), evidence,
                    )),
                ))
            return _lambda(_reverse_nat(a, b), lambda evidence: _app(
                "Int.lt.unshiftBoth", _negative_natural(_succ(a)), _negative_natural(_succ(b)),
                _app("Int.lt.negativeUnshiftEndpoints", a, b, _app(ih, b, evidence)),
            ))

        at_zero = (
            _lambda(_negative_order(_succ(a), _ZERO), lambda _: _TT) if to_natural
            else _lambda(_UNIT, lambda _: _app("Int.negativeNumeralLtMinusOne", a))
        )
        return _lambda(_NAT, lambda b: _nat_induct(
            lambda n: statement(_succ(a), n), at_zero,
            lambda m, _: next_case(m), b,
        ))

    return _theorem(
        "Int.lt.toNegativeNumerals" if to_natural else "Int.lt.fromNegativeNumerals",
        _pi(_NAT, motive),
        _lambda(_NAT, lambda a: _nat_induct(motive, _lambda(_NAT, base), step, a)),
    )


def _nominal_negative_natural_order_declarations():
    return [
        *_move_negative_endpoints(), *_negative_zero_bound(),
        _order_on_negative_numerals(to_natural=True), _order_on_negative_numerals(to_natural=False),
    ]
