"""Constructive trichotomy of the signed natural numeral order."""

from .arithmetic import _NAT, _ZERO, _app, _lambda, _pi, _succ, _theorem
from .arithmetic_induction import _eq, _refl, _transport
from .arithmetic_least import _below, _choose, _left, _nat_induct, _right
from .arithmetic_numeral import _SIGNED, _negative, _nonnegative, _signed_lt
from .arithmetic_order import _TT, _or


def _outcomes(domain, less, a, b):
    return less(a, b), _eq(domain, a, b), less(b, a)


def _trichotomy(domain, less, a, b):
    before, equal, after = _outcomes(domain, less, a, b)
    return _or(before, _or(equal, after))


def _introduce(domain, less, a, b, outcome, proof):
    before, equal, after = _outcomes(domain, less, a, b)
    if outcome == "less":
        return _left(before, _or(equal, after), proof)
    branch = _left(equal, after, proof) if outcome == "equal" else _right(equal, after, proof)
    return _right(before, _or(equal, after), branch)


def _compare_cases(domain, less, a, b, target, on_less, on_equal, on_greater, proof):
    before, equal, after = _outcomes(domain, less, a, b)
    return _choose(
        before, _or(equal, after), target, on_less,
        lambda rest: _choose(equal, after, target, on_equal, on_greater, rest),
        proof,
    )


def _natural_trichotomy():
    def claim(a, b):
        return _trichotomy(_NAT, _below, a, b)

    def produce(a, b, outcome, evidence):
        return _introduce(_NAT, _below, a, b, outcome, evidence)

    def base(b):
        return _nat_induct(
            lambda n: claim(_ZERO, n), produce(_ZERO, _ZERO, "equal", _refl(_NAT, _ZERO)),
            lambda n, _: produce(_ZERO, _succ(n), "less", _TT), b,
        )

    def step(a, ih):
        left = _succ(a)

        def lift(b):
            right = _succ(b)
            return _compare_cases(
                _NAT, _below, a, b, claim(left, right),
                lambda proof: produce(left, right, "less", proof),
                lambda equal: produce(left, right, "equal", _transport(
                    _NAT, a, b, equal, lambda i: _eq(_NAT, left, _succ(i)), _refl(_NAT, left),
                )),
                lambda proof: produce(left, right, "greater", proof),
                _app(ih, b),
            )

        return _lambda(_NAT, lambda b: _nat_induct(
            lambda n: claim(left, n), produce(left, _ZERO, "greater", _TT),
            lambda n, _: lift(n), b,
        ))

    def motive(a):
        return _pi(_NAT, lambda b: claim(a, b))

    return _theorem(
        "Nat.trichotomy", _pi(_NAT, motive),
        _lambda(_NAT, lambda a: _nat_induct(motive, _lambda(_NAT, base), step, a)),
    )


def _signed_trichotomy():
    def claim(a, b):
        return _trichotomy(_SIGNED, _signed_lt, a, b)

    def produce(a, b, outcome, evidence):
        return _introduce(_SIGNED, _signed_lt, a, b, outcome, evidence)

    def same_sign(a, b, positive):
        constructor = _nonnegative if positive else _negative
        left, right = constructor(a), constructor(b)
        return _compare_cases(
            _NAT, _below, a, b, claim(left, right),
            lambda proof: produce(left, right, "less" if positive else "greater", proof),
            lambda equal: produce(left, right, "equal", _transport(
                _NAT, a, b, equal, lambda n: _eq(_SIGNED, left, constructor(n)), _refl(_SIGNED, left),
            )),
            lambda proof: produce(left, right, "greater" if positive else "less", proof),
            _app("Nat.trichotomy", a, b),
        )

    def right(a, positive):
        left = (_nonnegative if positive else _negative)(a)
        return _lambda(_SIGNED, lambda b: _app(
            "SignedNumeral.rec0", _lambda(_SIGNED, lambda n: claim(left, n)),
            _lambda(_NAT, lambda m: (
                same_sign(a, m, True) if positive else produce(left, _nonnegative(m), "less", _TT)
            )),
            _lambda(_NAT, lambda m: (
                produce(left, _negative(m), "greater", _TT) if positive else same_sign(a, m, False)
            )),
            b,
        ))

    def motive(a):
        return _pi(_SIGNED, lambda b: claim(a, b))

    return _theorem(
        "SignedNumeral.trichotomy", _pi(_SIGNED, motive),
        _lambda(_SIGNED, lambda a: _app(
            "SignedNumeral.rec0", _lambda(_SIGNED, motive),
            _lambda(_NAT, lambda n: right(n, True)), _lambda(_NAT, lambda n: right(n, False)), a,
        )),
    )


def _signed_numeral_linear_declarations():
    return [_natural_trichotomy(), _signed_trichotomy()]
