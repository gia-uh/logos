"""Constructive finite-cover decision for signed existential predicates."""

from .arithmetic import _INT, _NAT, _app, _arrow, _lambda, _pi, _theorem, _universe
from .arithmetic_least import _below, _bounded_witness, _bounded_witness_body, _choose, _decides, _left, _no_before, _right
from .arithmetic_order import _FALSE, _not, _or

_PREDICATE = _arrow(_INT, _universe())
_ENUMERATION = _arrow(_NAT, _INT)
_EXISTS = "logic.Exists.0.0"
_AND = "logic.And.0.0"


def _exists(predicate):
    return _app(_EXISTS, _INT, predicate)


def _pull_back(predicate, enumerate_):
    return _lambda(_NAT, lambda n: _app(predicate, _app(enumerate_, n)))


def _cover(predicate, enumerate_, bound):
    pulled_back = _pull_back(predicate, enumerate_)
    return _pi(_INT, lambda value: _arrow(_app(predicate, value), _bounded_witness(pulled_back, bound)))


def _unpack_bounded(pulled_back, bound, result, method, evidence):
    def step(n, witness):
        before = _below(n, bound)
        at_n = _app(pulled_back, n)
        return _app(
            f"{_AND}.elim.0", before, at_n,
            _lambda(_bounded_witness_body(pulled_back, bound, n), lambda _: result),
            _lambda(before, lambda lt: _lambda(at_n, lambda property_: method(n, lt, property_))),
            witness,
        )

    return _app(
        f"{_EXISTS}.elim.0", _NAT, _lambda(_NAT, lambda n: _bounded_witness_body(pulled_back, bound, n)),
        _lambda(_bounded_witness(pulled_back, bound), lambda _: result),
        _lambda(_NAT, lambda n: _lambda(
            _bounded_witness_body(pulled_back, bound, n), lambda pair: step(n, pair),
        )),
        evidence,
    )


def _finite_cover_existential():
    def bind(make, method):
        return make(_PREDICATE, lambda p: make(_ENUMERATION, lambda enumerate_: make(
            _NAT, lambda bound: make(_cover(p, enumerate_, bound), lambda covers: make(
                _decides(_pull_back(p, enumerate_)), lambda decision: method(p, enumerate_, bound, covers, decision),
            )),
        )))

    def proof(p, enumerate_, bound, covers, decision):
        pulled_back = _pull_back(p, enumerate_)
        exists = _exists(p)
        no_exist = _not(exists)

        def introduce(witness):
            return _unpack_bounded(
                pulled_back, bound, _or(exists, no_exist),
                lambda n, _, property_: _left(
                    exists, no_exist, _app(f"{_EXISTS}.intro", _INT, p, _app(enumerate_, n), property_),
                ),
                witness,
            )

        def reject(none):
            def no_bounded(value, property_):
                return _unpack_bounded(
                    pulled_back, bound, _FALSE,
                    lambda n, before, member: _app(none, n, before, member),
                    _app(covers, value, property_),
                )

            def refute(witness):
                return _app(
                    f"{_EXISTS}.elim.0", _INT, p, _lambda(exists, lambda _: _FALSE),
                    _lambda(_INT, lambda value: _lambda(
                        _app(p, value), lambda member: no_bounded(value, member),
                    )),
                    witness,
                )

            return _right(exists, no_exist, _lambda(exists, refute))

        return _choose(
            _bounded_witness(pulled_back, bound), _no_before(pulled_back, bound), _or(exists, no_exist),
            introduce, reject, _app("Nat.existsBelowDecidable", pulled_back, decision, bound),
        )

    return _theorem(
        "Int.existsDecidableWithFiniteCover",
        bind(_pi, lambda p, _, bound, covers, decision: _or(_exists(p), _not(_exists(p)))),
        bind(_lambda, proof),
    )


def _finite_cover_divisibility_declarations():
    return [_finite_cover_existential()]


def _nonpositive_discriminator():
    from .arithmetic_compact import _MAGNITUDE, _POSITIVE, _curried_definition
    from .arithmetic_order import _UNIT

    def classify(n):
        universe = _universe()
        return _app(
            "Int.rec1", _lambda(_INT, lambda _: universe),
            _lambda(_MAGNITUDE, lambda m: _app(
                "Magnitude.rec1", _lambda(_MAGNITUDE, lambda _: universe),
                _UNIT, _lambda(_POSITIVE, lambda _: _FALSE), m,
            )),
            _lambda(_MAGNITUDE, lambda _: _UNIT), n,
        )

    return _curried_definition("Int.isNotPositive", (_INT,), _universe(), classify)


def _negated_magnitude_is_not_positive():
    from .arithmetic_compact import _MAGNITUDE, _POSITIVE
    from .arithmetic_order import _TT

    def claim(m):
        return _app("Int.isNotPositive", _app("Int.neg", _app("Int.nonneg", m)))

    return _theorem(
        "Int.negatedMagnitudeIsNotPositive", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), _TT, _lambda(_POSITIVE, lambda _: _TT), m,
        )),
    )


def _positive_distinct_from_nonpositive():
    from .arithmetic_compact import _POSITIVE, _positive
    from .arithmetic_induction import _eq, _transport

    def positive(n):
        return _app("Int.nonneg", _positive(n))

    def sign(i):
        return _app("Int.isNotPositive", i)

    def claim(n, i):
        return _arrow(sign(i), _arrow(_eq(_INT, positive(n), i), _FALSE))

    def proof(n, i):
        return _lambda(sign(i), lambda not_positive: _lambda(_eq(_INT, positive(n), i), lambda equality: _app(
            _transport(
                _INT, positive(n), i, equality,
                lambda x: _arrow(sign(x), _FALSE), _lambda(_FALSE, lambda bad: bad),
            ),
            not_positive,
        )))

    return _theorem(
        "Int.positiveDistinctFromNonpositive",
        _pi(_POSITIVE, lambda n: _pi(_INT, lambda i: claim(n, i))),
        _lambda(_POSITIVE, lambda n: _lambda(_INT, lambda i: proof(n, i))),
    )


def _exclude_negative_quotient():
    from .arithmetic_compact import _MAGNITUDE, _POSITIVE, _positive
    from .arithmetic_induction import _eq

    def left(n):
        return _app("Int.nonneg", _positive(n))

    def right(d, q):
        return _app("Int.mul", _app("Int.nonneg", d), _app("Int.negSucc", q))

    def claim(d, n, q):
        return _arrow(_eq(_INT, left(n), right(d, q)), _FALSE)

    def proof(d, n, q):
        mag_product = _app("Magnitude.mul", d, _app("Magnitude.succ", q))
        return _app(
            "Int.positiveDistinctFromNonpositive", n, right(d, q),
            _app("Int.negatedMagnitudeIsNotPositive", mag_product),
        )

    return _theorem(
        "Int.noNegativeQuotientOfPositive",
        _pi(_MAGNITUDE, lambda d: _pi(_POSITIVE, lambda n: _pi(_MAGNITUDE, lambda q: claim(d, n, q)))),
        _lambda(_MAGNITUDE, lambda d: _lambda(_POSITIVE, lambda n: _lambda(_MAGNITUDE, lambda q: proof(d, n, q)))),
    )


def _positive_quotient_declarations():
    return [
        _nonpositive_discriminator(), _negated_magnitude_is_not_positive(),
        _positive_distinct_from_nonpositive(), _exclude_negative_quotient(),
        _numeral_when_negatives_excluded(),
        _above_one_representation(),
    ]


def _natural_numeral(q):
    from .arithmetic_induction import _eq, _from_nat

    return _app(_EXISTS, _NAT, _lambda(_NAT, lambda n: _eq(_INT, _app("Int.nonneg", _from_nat(n)), q)))


def _numeral_when_negatives_excluded():
    from .arithmetic import _ZERO
    from .arithmetic_compact import _MAGNITUDE, _POSITIVE, _positive
    from .arithmetic_induction import _eq, _from_nat, _preimage_eliminate, _refl

    def rejected(p):
        return _pi(_MAGNITUDE, lambda m: _arrow(_app(p, _app("Int.negSucc", m)), _FALSE))

    def nonnegative_quotient(m):
        def goal(v):
            return _natural_numeral(_app("Int.nonneg", v))

        def witness(n):
            value = _app("Int.nonneg", _from_nat(n))
            return _app(
                f"{_EXISTS}.intro", _NAT,
                _lambda(_NAT, lambda i: _eq(_INT, _app("Int.nonneg", _from_nat(i)), value)),
                n, _refl(_INT, value),
            )

        return _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, goal), witness(_ZERO),
            _lambda(_POSITIVE, lambda p: _preimage_eliminate(
                _positive(p), _app("Positive.preimage", p), goal, witness,
            )),
            m,
        )

    def claim(p, q):
        return _arrow(_app(p, q), _natural_numeral(q))

    def prove(p, reject, q):
        def negative(m):
            value = _app("Int.negSucc", m)
            return _lambda(_app(p, value), lambda witness: _app(
                "logic.False.elim.0", _lambda(_FALSE, lambda _: _natural_numeral(value)),
                _app(reject, m, witness),
            ))

        return _app(
            "Int.rec0", _lambda(_INT, lambda value: claim(p, value)),
            _lambda(_MAGNITUDE, lambda m: _lambda(
                _app(p, _app("Int.nonneg", m)), lambda _: nonnegative_quotient(m),
            )),
            _lambda(_MAGNITUDE, negative), q,
        )

    return _theorem(
        "Int.naturalNumeralWhenNegativesExcluded",
        _pi(_PREDICATE, lambda p: _arrow(rejected(p), _pi(_INT, lambda q: claim(p, q)))),
        _lambda(_PREDICATE, lambda p: _lambda(rejected(p), lambda reject: _lambda(_INT, lambda q: prove(p, reject, q)))),
    )


def _above_one_representation():
    from .arithmetic_compact import _MAGNITUDE, _POSITIVE, _int_literal, _positive
    from .arithmetic_induction import _eq, _refl
    from .arithmetic_order import _EMPTY, _absurd, _int_lt

    one = _int_literal(1)

    def signed(p):
        return _app("Int.nonneg", _positive(p))

    def represented(i):
        return _app(_EXISTS, _POSITIVE, _lambda(_POSITIVE, lambda p: _eq(_INT, signed(p), i)))

    def claim(i):
        return _arrow(_int_lt(one, i), represented(i))

    def positive(m):
        return _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, lambda n: claim(_app("Int.nonneg", n))),
            _lambda(_EMPTY, lambda bad: _absurd(represented(_int_literal(0)), bad)),
            _lambda(_POSITIVE, lambda p: _lambda(_int_lt(one, signed(p)), lambda _: _app(
                f"{_EXISTS}.intro", _POSITIVE, _lambda(_POSITIVE, lambda q: _eq(_INT, signed(q), signed(p))),
                p, _refl(_INT, signed(p)),
            ))),
            m,
        )

    return _theorem(
        "Int.aboveOneHasPositiveMagnitude", _pi(_INT, claim),
        _lambda(_INT, lambda i: _app(
            "Int.rec0", _lambda(_INT, claim), _lambda(_MAGNITUDE, positive),
            _lambda(_MAGNITUDE, lambda m: _lambda(_EMPTY, lambda bad: _absurd(
                represented(_app("Int.negSucc", m)), bad,
            ))),
            i,
        )),
    )
