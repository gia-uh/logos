"""Decidable equality of compact integers through their signed numerals."""

from .arithmetic import _INT, _NAT, _app, _lambda, _pi, _theorem, _universe
from .arithmetic_compact import _MAGNITUDE, _int_cases
from .arithmetic_induction import _eq, _from_nat, _refl, _transport
from .arithmetic_least import _choose, _left, _right
from .arithmetic_numeral import _SIGNED, _image, _negative, _nonnegative, _representable
from .arithmetic_order import _FALSE, _TT, _UNIT, _not, _or


def _decision(a, b):
    equal = _eq(_INT, a, b)
    return _or(equal, _not(equal))


def _numeral_equality():
    def claim(a, b):
        return _decision(_image(a), _image(b))

    def same_sign(n, m, constructor):
        a, b = _image(constructor(n)), _image(constructor(m))
        equal = _eq(_INT, a, b)
        same_nat = _eq(_NAT, n, m)

        def accept(path):
            return _left(equal, _not(equal), _transport(
                _NAT, n, m, path, lambda k: _eq(_INT, a, _image(constructor(k))), _refl(_INT, a),
            ))

        def reject(no_natural):
            def contradict(path):
                left = _from_nat(n)
                payload = _transport(
                    _INT, a, b, path,
                    lambda i: _eq(_MAGNITUDE, left, _int_cases(_MAGNITUDE, lambda x: x, lambda y: y, i)),
                    _refl(_MAGNITUDE, left),
                )
                return _app(no_natural, _app("Magnitude.fromNatInjective", n, m, payload))

            return _right(equal, _not(equal), _lambda(equal, contradict))

        return _choose(
            same_nat, _not(same_nat), _decision(a, b), accept, reject, _app("Nat.eqDecidable", n, m),
        )

    def mixed(a, b, first_positive):
        left, right = _image(a), _image(b)
        equal = _eq(_INT, left, right)
        same, different = (_UNIT, _FALSE) if first_positive else (_FALSE, _UNIT)

        def sign(i):
            result = _universe()
            return _app(
                "Int.rec1", _lambda(_INT, lambda _: result),
                _lambda(_MAGNITUDE, lambda _: same), _lambda(_MAGNITUDE, lambda _: different),
                i,
            )

        return _right(equal, _not(equal), _lambda(equal, lambda path: _transport(
            _INT, left, right, path, sign, _TT,
        )))

    def case(n, first_positive):
        constructor = _nonnegative if first_positive else _negative
        left = constructor(n)
        return _lambda(_SIGNED, lambda b: _app(
            "SignedNumeral.rec0", _lambda(_SIGNED, lambda y: claim(left, y)),
            _lambda(_NAT, lambda m: (
                same_sign(n, m, constructor) if first_positive else mixed(left, _nonnegative(m), False)
            )),
            _lambda(_NAT, lambda m: (
                mixed(left, _negative(m), True) if first_positive else same_sign(n, m, constructor)
            )),
            b,
        ))

    def motive(a):
        return _pi(_SIGNED, lambda b: claim(a, b))

    return _theorem(
        "SignedNumeral.imageEqDecidable", _pi(_SIGNED, motive),
        _lambda(_SIGNED, lambda a: _app(
            "SignedNumeral.rec0", _lambda(_SIGNED, motive),
            _lambda(_NAT, lambda n: case(n, True)),
            _lambda(_NAT, lambda n: case(n, False)),
            a,
        )),
    )


def _signed_equality():
    def eliminate(i, target, body):
        def evidence(code):
            return _eq(_INT, _image(code), i)

        return _app(
            "logic.Exists.0.0.elim.0", _SIGNED, _lambda(_SIGNED, evidence),
            _lambda(_representable(i), lambda _: target),
            _lambda(_SIGNED, lambda code: _lambda(evidence(code), lambda eq: body(code, eq))),
            _app("SignedNumeral.toIntSurjective", i),
        )

    def proof(a, b):
        def use_left(left, at_a):
            def use_right(right, at_b):
                original = _app("SignedNumeral.imageEqDecidable", left, right)
                moved_left = _transport(
                    _INT, _image(left), a, at_a, lambda i: _decision(i, _image(right)), original,
                )
                return _transport(_INT, _image(right), b, at_b, lambda j: _decision(a, j), moved_left)

            return eliminate(b, _decision(a, b), use_right)

        return eliminate(a, _decision(a, b), use_left)

    return _theorem(
        "Int.eqDecidable", _pi(_INT, lambda a: _pi(_INT, lambda b: _decision(a, b))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: proof(a, b))),
    )


def _compact_equality_decision_declarations():
    return [_numeral_equality(), _signed_equality()]
