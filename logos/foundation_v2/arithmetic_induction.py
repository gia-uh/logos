"""Induction on compact magnitudes via a checked natural representation bridge."""

from .arithmetic import (
    _NAT, _ZERO, _app, _arrow, _global, _inductive, _lambda, _nat_literal, _pi, _succ, _theorem, _universe,
)
from .arithmetic_compact import (
    _DIGIT, _INT, _MAGNITUDE, _POSITIVE, _curried_definition, _digit,
    _int_literal, _magnitude_literal, _positive, _positive_induct,
)
from .arithmetic_least import _nat_induct


def _from_nat(n):
    return _app("Magnitude.fromNat", n)


def _mag_succ(m):
    return _app("Magnitude.succ", m)


def _nat_scale8(n):
    return _app("Nat.scale8", n)


def _join(d, m):
    return _app("Magnitude.joinDigit", d, m)


def _iterate(operation, initial, count):
    result = initial
    for _ in range(count):
        result = operation(result)
    return result


def _eq(domain, a, b):
    return _app("logic.Eq.0", domain, a, b)


def _refl(domain, a):
    return _app("logic.Eq.0.refl", domain, a)


def _transport(domain, a, b, path, predicate, proof):
    return _app(
        "logic.Eq.0.elim.0", domain, a,
        _lambda(domain, lambda x: _lambda(_eq(domain, a, x), lambda _: predicate(x))),
        proof, b, path,
    )


def _succ8_join():
    def claim(m):
        return _eq(_MAGNITUDE, _iterate(_mag_succ, _join(_digit(0), m), 8),
                   _join(_digit(0), _mag_succ(m)))

    def proof(m):
        return _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim),
            _refl(_MAGNITUDE, _magnitude_literal(8)),
            _lambda(_POSITIVE, lambda p: _refl(
                _MAGNITUDE, _join(_digit(0), _mag_succ(_positive(p))),
            )), m,
        )

    return _theorem("Magnitude.succ8Join", _pi(_MAGNITUDE, claim), _lambda(_MAGNITUDE, proof))


def _scale_bridge():
    def sides(n):
        return _from_nat(_nat_scale8(n)), _join(_digit(0), _from_nat(n))

    def claim(n):
        return _eq(_MAGNITUDE, *sides(n))

    def step(n, ih):
        a, b = sides(n)
        return _transport(
            _MAGNITUDE, b, a,
            _app("Magnitude.eqSymm", a, b, ih),
            lambda x: _eq(_MAGNITUDE, _iterate(_mag_succ, x, 8), _join(_digit(0), _mag_succ(_from_nat(n)))),
            _app("Magnitude.succ8Join", _from_nat(n)),
        )

    return _theorem(
        "Magnitude.scaleBridge", _pi(_NAT, claim),
        _lambda(_NAT, lambda n: _nat_induct(
            claim, _refl(_MAGNITUDE, _magnitude_literal(0)), step, n,
        )),
    )


def _magnitude_eq_symm():
    def claim(a, b):
        return _arrow(_eq(_MAGNITUDE, a, b), _eq(_MAGNITUDE, b, a))

    def proof(a, b):
        return _lambda(_eq(_MAGNITUDE, a, b), lambda e: _transport(
            _MAGNITUDE, a, b, e, lambda x: _eq(_MAGNITUDE, x, a), _refl(_MAGNITUDE, a),
        ))

    return _theorem(
        "Magnitude.eqSymm",
        _pi(_MAGNITUDE, lambda a: _pi(_MAGNITUDE, lambda b: claim(a, b))),
        _lambda(_MAGNITUDE, lambda a: _lambda(_MAGNITUDE, lambda b: proof(a, b))),
    )


def _preimage(m):
    return _app("Magnitude.preimage", m)


def _found(n):
    return _app("Magnitude.found", n)


def _preimage_eliminate(m, present, goal, method):
    return _app(
        "Magnitude.preimage.rec0",
        _lambda(_MAGNITUDE, lambda x: _lambda(_preimage(x), lambda _: goal(x))),
        _lambda(_NAT, method), m, present,
    )


def _preimage_step(identifier, value, prove):
    return _theorem(
        identifier,
        _pi(_MAGNITUDE, lambda m: _arrow(_preimage(m), _preimage(value(m)))),
        _lambda(_MAGNITUDE, lambda m: _lambda(_preimage(m), lambda present: _preimage_eliminate(
            m, present, lambda x: _preimage(value(x)), prove,
        ))),
    )


def _shift_preimage(n):
    scale = _nat_scale8(n)
    return _transport(
        _MAGNITUDE, _from_nat(scale), _join(_digit(0), _from_nat(n)),
        _app("Magnitude.scaleBridge", n), _preimage, _found(scale),
    )


def _positive_preimage():
    def claim(p):
        return _preimage(_positive(p))

    def step(digit, high, ih):
        def at(n):
            return _positive(_app("Positive.more", _digit(n), high))

        previous = _app("Magnitude.preimageShift", _positive(high), ih)
        digits = [previous]
        for n in range(1, 8):
            digits.append(_app("Magnitude.preimageSucc", at(n - 1), digits[-1]))

        return _app(
            "Digit.rec0",
            _lambda(_DIGIT, lambda d: claim(_app("Positive.more", d, high))),
            *digits, digit,
        )

    return _theorem(
        "Positive.preimage", _pi(_POSITIVE, claim),
        _lambda(_POSITIVE, lambda p: _positive_induct(
            claim, [_found(_nat_literal(k)) for k in range(1, 8)], step, p,
        )),
    )


def _magnitude_induction_bridge():
    predicate = _arrow(_MAGNITUDE, _universe())

    def at(p, value):
        return _app(p, value)

    def hypotheses(p):
        return _pi(_MAGNITUDE, lambda m: _arrow(at(p, m), at(p, _mag_succ(m))))

    def proof(p, base, step, m):
        def proof_at_nat(n):
            return _nat_induct(
                lambda k: at(p, _from_nat(k)), base,
                lambda k, ih: _app(step, _from_nat(k), ih), n,
            )

        present = _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, _preimage), _found(_ZERO),
            _lambda(_POSITIVE, lambda pos: _app("Positive.preimage", pos)), m,
        )
        return _app(
            "Magnitude.preimage.rec0",
            _lambda(_MAGNITUDE, lambda x: _lambda(_preimage(x), lambda _: at(p, x))),
            _lambda(_NAT, proof_at_nat), m, present,
        )

    return _theorem(
        "Magnitude.induction",
        _pi(predicate, lambda p: _arrow(
            at(p, _magnitude_literal(0)), _arrow(hypotheses(p), _pi(_MAGNITUDE, lambda m: at(p, m))),
        )),
        _lambda(predicate, lambda p: _lambda(at(p, _magnitude_literal(0)), lambda base: _lambda(
            hypotheses(p), lambda step: _lambda(_MAGNITUDE, lambda m: proof(p, base, step, m)),
        ))),
    )


def _magnitude_induction_declarations():
    """Requires logic.Eq.0 with eliminator .elim.0."""
    return [
        _curried_definition(
            "Magnitude.fromNat", (_NAT,), _MAGNITUDE,
            lambda n: _nat_induct(
                lambda _: _MAGNITUDE, _magnitude_literal(0), lambda _, ih: _mag_succ(ih), n,
            ),
        ),
        _curried_definition(
            "Nat.scale8", (_NAT,), _NAT, lambda n: _nat_induct(
                lambda _: _NAT, _ZERO, lambda _, ih: _iterate(_succ, ih, 8), n,
            ),
        ),
        _magnitude_eq_symm(),
        _succ8_join(),
        _scale_bridge(),
        _inductive("Magnitude.preimage", [
            ("Magnitude.found", (_NAT,), (_from_nat({"tag": "var", "index": 0}),)),
        ], indices=(_MAGNITUDE,)),
        _preimage_step("Magnitude.preimageSucc", _mag_succ, lambda n: _found(_succ(n))),
        _preimage_step("Magnitude.preimageShift", lambda m: _join(_digit(0), m), _shift_preimage),
        _positive_preimage(),
        _magnitude_induction_bridge(),
    ]



def _int_induction_from_zero():
    from .arithmetic_order import _EMPTY, _absurd, _int_le

    predicate = _arrow(_INT, _universe())
    zero = _int_literal(0)
    one = _int_literal(1)

    def nonneg(m):
        return _app("Int.nonneg", m)

    def neg(m):
        return _app("Int.negSucc", m)

    def step_type(p):
        return _pi(_INT, lambda i: _arrow(
            _int_le(zero, i), _arrow(_app(p, i), _app(p, _app("Int.add", i, one))),
        ))

    def goal(p, i):
        return _arrow(_int_le(zero, i), _app(p, i))

    def from_nonnegative(p, base, step, m):
        previous = _app(
            "Magnitude.induction", _lambda(_MAGNITUDE, lambda n: _app(p, nonneg(n))), base,
            _lambda(_MAGNITUDE, lambda n: _lambda(_app(p, nonneg(n)), lambda at_n: _app(
                step, nonneg(n), _app("Int.zeroLeNonnegative", n), at_n,
            ))),
            m,
        )
        return _lambda(_int_le(zero, nonneg(m)), lambda _: previous)

    return _theorem(
        "Int.inductFromZero",
        _pi(predicate, lambda p: _arrow(
            _app(p, zero), _arrow(step_type(p), _pi(_INT, lambda i: goal(p, i))),
        )),
        _lambda(predicate, lambda p: _lambda(_app(p, zero), lambda base: _lambda(
            step_type(p), lambda step: _lambda(_INT, lambda i: _app(
                "Int.rec0", _lambda(_INT, lambda x: goal(p, x)),
                _lambda(_MAGNITUDE, lambda m: from_nonnegative(p, base, step, m)),
                _lambda(_MAGNITUDE, lambda m: _lambda(_EMPTY, lambda bad: _absurd(_app(p, neg(m)), bad))),
                i,
            )),
        ))),
    )


def _signed_induction_declarations():
    return [*_magnitude_induction_declarations(), _int_induction_from_zero()]


def _compact_numerals_injective():

    def premise(a, b):
        return _eq(_MAGNITUDE, _from_nat(a), _from_nat(b))

    def result(a, b):
        return _arrow(premise(a, b), _eq(_NAT, a, b))

    def motive(a):
        return _pi(_NAT, lambda b: result(a, b))

    def at_zero(b):
        return _nat_induct(
            lambda n: result(_ZERO, n),
            _lambda(premise(_ZERO, _ZERO), lambda _: _refl(_NAT, _ZERO)),
            lambda n, _: _lambda(premise(_ZERO, _succ(n)), lambda equality: _app(
                "logic.False.elim.0", _lambda(_global("logic.False"), lambda _: _eq(_NAT, _ZERO, _succ(n))),
                _app("Magnitude.zeroNotSucc", _from_nat(n), equality),
            )),
            b,
        )

    def at_successor(a, ih):
        left = _succ(a)

        def zero_case(equality):
            return _app(
                "logic.False.elim.0", _lambda(_global("logic.False"), lambda _: _eq(_NAT, left, _ZERO)),
                _app("Magnitude.zeroNotSucc", _from_nat(a), _app(
                    "Magnitude.eqSymm", _from_nat(left), _from_nat(_ZERO), equality,
                )),
            )

        def nonzero_case(b, equality):
            smaller = _app(
                ih, b, _app("Magnitude.succInjective", _from_nat(a), _from_nat(b), equality),
            )
            return _transport(
                _NAT, a, b, smaller, lambda n: _eq(_NAT, left, _succ(n)), _refl(_NAT, left),
            )

        return _lambda(_NAT, lambda b: _nat_induct(
            lambda n: result(left, n),
            _lambda(premise(left, _ZERO), zero_case),
            lambda n, _: _lambda(premise(left, _succ(n)), lambda equality: nonzero_case(n, equality)),
            b,
        ))

    return _theorem(
        "Magnitude.fromNatInjective", _pi(_NAT, motive),
        _lambda(_NAT, lambda a: _nat_induct(motive, _lambda(_NAT, at_zero), at_successor, a)),
    )
