"""Signed natural numerals and exact compact-integer representations."""

from .arithmetic import _INT, _NAT, _ZERO, _app, _global, _inductive, _lambda, _pi, _theorem
from .arithmetic_compact import _MAGNITUDE, _POSITIVE, _curried_definition, _positive
from .arithmetic_induction import _eq, _from_nat, _preimage_eliminate, _refl

_SIGNED = _global("SignedNumeral")
_EXISTS = "logic.Exists.0.0"


def _nonnegative(n):
    return _app("SignedNumeral.nonneg", n)


def _negative(n):
    return _app("SignedNumeral.negSucc", n)


def _image(n):
    return _app("SignedNumeral.toInt", n)


def _representable(i):
    return _app(_EXISTS, _SIGNED, _lambda(_SIGNED, lambda n: _eq(_INT, _image(n), i)))


def _signed_numerals():
    return _inductive("SignedNumeral", [
        ("SignedNumeral.nonneg", (_NAT,), ()),
        ("SignedNumeral.negSucc", (_NAT,), ()),
    ], eliminators=(0, 1))


def _signed_to_int():
    def proof(n):
        return _app(
            "SignedNumeral.rec0", _lambda(_SIGNED, lambda _: _INT),
            _lambda(_NAT, lambda value: _app("Int.nonneg", _from_nat(value))),
            _lambda(_NAT, lambda value: _app("Int.negSucc", _from_nat(value))),
            n,
        )

    return _curried_definition("SignedNumeral.toInt", (_SIGNED,), _INT, proof)


def _signed_coverage():
    def method(sign, build):
        def proof(m):
            def at(value):
                return _representable(_app(sign, value))

            def witness(n):
                i = _app(sign, _from_nat(n))
                return _app(
                    f"{_EXISTS}.intro", _SIGNED, _lambda(_SIGNED, lambda numeral: _eq(_INT, _image(numeral), i)),
                    build(n), _refl(_INT, i),
                )

            return _app(
                "Magnitude.rec0", _lambda(_MAGNITUDE, at), witness(_ZERO),
                _lambda(_POSITIVE, lambda p: _preimage_eliminate(
                    _positive(p), _app("Positive.preimage", p), at, witness,
                )),
                m,
            )

        return _lambda(_MAGNITUDE, proof)

    return _theorem(
        "SignedNumeral.toIntSurjective", _pi(_INT, _representable),
        _lambda(_INT, lambda i: _app(
            "Int.rec0", _lambda(_INT, _representable),
            method("Int.nonneg", _nonnegative), method("Int.negSucc", _negative), i,
        )),
    )


def _signed_numeral_declarations():
    return [_signed_numerals(), _signed_to_int(), _signed_coverage(), _signed_image_injective()]


def _signed_image_injective():
    from .arithmetic import _arrow, _universe
    from .arithmetic_compact import _int_cases
    from .arithmetic_induction import _transport

    unit = _global("Order.unit")
    false = _global("logic.False")

    def pair_equal(a, b):
        return _eq(_SIGNED, a, b)

    def equal_image(a, b):
        return _eq(_INT, _image(a), _image(b))

    def goal(a, b):
        return _arrow(equal_image(a, b), pair_equal(a, b))

    def apply_payload(i):
        return _int_cases(_MAGNITUDE, lambda m: m, lambda m: m, i)

    def same_sign(build, n, m):
        a, b = build(n), build(m)

        def proof(equality):
            payload = _transport(
                _INT, _image(a), _image(b), equality,
                lambda j: _eq(_MAGNITUDE, _from_nat(n), apply_payload(j)), _refl(_MAGNITUDE, _from_nat(n)),
            )
            index = _app("Magnitude.fromNatInjective", n, m, payload)
            return _transport(_NAT, n, m, index, lambda k: pair_equal(a, build(k)), _refl(_SIGNED, a))

        return _lambda(equal_image(a, b), proof)

    def opposite_sign(a, b, positive_first):
        def is_first_sign(i):
            good, bad = (unit, false) if positive_first else (false, unit)
            return _app(
                "Int.rec1", _lambda(_INT, lambda _: _universe()),
                _lambda(_MAGNITUDE, lambda _: good), _lambda(_MAGNITUDE, lambda _: bad), i,
            )

        def refute(equality):
            return _app(
                "logic.False.elim.0", _lambda(false, lambda _: pair_equal(a, b)),
                _transport(_INT, _image(a), _image(b), equality, is_first_sign, _app("Order.tt")),
            )

        return _lambda(equal_image(a, b), refute)

    def method(n, positive):
        build = _nonnegative if positive else _negative
        a = build(n)
        return _lambda(_SIGNED, lambda b: _app(
            "SignedNumeral.rec0", _lambda(_SIGNED, lambda y: goal(a, y)),
            _lambda(_NAT, lambda m: (
                same_sign(build, n, m) if positive else opposite_sign(a, _nonnegative(m), False)
            )),
            _lambda(_NAT, lambda m: (
                opposite_sign(a, _negative(m), True) if positive else same_sign(build, n, m)
            )),
            b,
        ))

    def motive(a):
        return _pi(_SIGNED, lambda b: goal(a, b))

    return _theorem(
        "SignedNumeral.toIntInjective", _pi(_SIGNED, motive),
        _lambda(_SIGNED, lambda a: _app(
            "SignedNumeral.rec0", _lambda(_SIGNED, motive),
            _lambda(_NAT, lambda n: method(n, True)), _lambda(_NAT, lambda n: method(n, False)), a,
        )),
    )


def _signed_lt(a, b):
    return _app("SignedNumeral.lt", a, b)


def _signed_le(a, b):
    return _app("SignedNumeral.le", a, b)


def _signed_numeral_order_declarations():
    from .arithmetic import _universe
    from .arithmetic_least import _below
    from .arithmetic_order import _EMPTY, _UNIT, _or

    universe = _universe()

    def strict(a, b):
        def on_right(n, *, positive):
            return _app(
                "SignedNumeral.rec1", _lambda(_SIGNED, lambda _: universe),
                _lambda(_NAT, lambda m: _below(n, m) if positive else _UNIT),
                _lambda(_NAT, lambda m: _EMPTY if positive else _below(m, n)),
                b,
            )

        return _app(
            "SignedNumeral.rec1", _lambda(_SIGNED, lambda _: universe),
            _lambda(_NAT, lambda n: on_right(n, positive=True)),
            _lambda(_NAT, lambda n: on_right(n, positive=False)),
            a,
        )

    return [
        _curried_definition("SignedNumeral.lt", (_SIGNED, _SIGNED), universe, strict),
        _curried_definition(
            "SignedNumeral.le", (_SIGNED, _SIGNED), universe,
            lambda a, b: _or(_eq(_SIGNED, a, b), _signed_lt(a, b)),
        ),
    ]
