"""Natural recursion for source definitions with fixed parameters."""
from .arithmetic import _NAT, _ZERO, _app, _arrow, _lambda, _nat_literal, _nat_rec, _pi, _succ, _theorem
from .arithmetic_compact import (
    _DIGIT, _INT, _MAGNITUDE, _POSITIVE, _curried_definition, _digit, _digit_cases,
    _int_cases, _int_literal, _magnitude_cases, _positive, _positive_induct,
)
from .arithmetic_induction import _eq, _from_nat, _iterate, _mag_succ, _refl, _transport


def _rank(m):
    return _app("program.Magnitude.rank", m)


def _scale(n, digit=0):
    return _iterate(_succ, _app("Nat.scale8", n), digit)


def _positive_rank():
    def step(low, _, rank):
        offset = _digit_cases(_arrow(_NAT, _NAT), low, [
            _lambda(_NAT, lambda n: _iterate(_succ, n, d)) for d in range(8)
        ])
        return _app(offset, _scale(rank))

    return _curried_definition("program.Positive.rank", (_POSITIVE,), _NAT, lambda p: _positive_induct(
        lambda _: _NAT, [_nat_literal(d) for d in range(1, 8)],
        step, p,
    ))


def _rank_inverse():
    def goal(m):
        return _eq(_MAGNITUDE, _from_nat(_rank(m)), m)

    def step(m):
        left = _rank(_mag_succ(m))
        right = _succ(_rank(m))

        def proof(inverse):
            at_successor = _transport(
                _MAGNITUDE, _from_nat(_rank(m)), m, inverse,
                lambda x: _eq(_MAGNITUDE, _mag_succ(_from_nat(_rank(m))), _mag_succ(x)),
                _refl(_MAGNITUDE, _mag_succ(_from_nat(_rank(m)))),
            )
            return _transport(
                _NAT, right, left, _symm(_NAT, left, right, _app("program.Magnitude.rankSuccessor", m)),
                lambda x: _eq(_MAGNITUDE, _from_nat(x), _mag_succ(m)), at_successor,
            )

        return _lambda(goal(m), proof)

    def body(m):
        return _app("Magnitude.induction", _lambda(_MAGNITUDE, goal),
                    _refl(_MAGNITUDE, _from_nat(_ZERO)), _lambda(_MAGNITUDE, step), m)

    return _theorem("program.Magnitude.rankInverse", _pi(_MAGNITUDE, goal), _lambda(_MAGNITUDE, body))


def _symm(domain, left, right, proof):
    return _transport(domain, left, right, proof, lambda x: _eq(domain, x, left), _refl(domain, left))


def _rank_successor():
    def goal(m):
        return _eq(_NAT, _rank(_mag_succ(m)), _succ(_rank(m)))

    def step(low, high, induct):
        m = _positive(high)
        left, right = _rank(_mag_succ(m)), _succ(_rank(m))
        carry = _transport(
            _NAT, right, left,
            _symm(_NAT, left, right, induct),
            lambda x: _eq(_NAT, _scale(x), _scale(right)), _refl(_NAT, _scale(right)),
        )
        motive = _lambda(_DIGIT, lambda digit: goal(_positive(_app("Positive.more", digit, high))))
        return _app("Digit.rec0", motive, *[_refl(_NAT, _scale(_rank(m), d + 1)) for d in range(7)], carry, low)

    def body(m):
        return _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, goal), _refl(_NAT, _nat_literal(1)),
            _lambda(_POSITIVE, lambda p: _positive_induct(
                lambda v: goal(_positive(v)),
                [_refl(_NAT, _nat_literal(d + 1)) for d in range(1, 8)], step, p,
            )), m,
        )

    return _theorem("program.Magnitude.rankSuccessor", _pi(_MAGNITUDE, goal), _lambda(_MAGNITUDE, body))


def _recursion_index_declarations():
    return [
        _positive_rank(),
        _curried_definition("program.Magnitude.rank", (_MAGNITUDE,), _NAT, lambda m: _magnitude_cases(
            _NAT, _ZERO, lambda p: _app("program.Positive.rank", p), m,
        )),
        _rank_successor(),
        _rank_inverse(),
    ]


_STEP = _arrow(_INT, _arrow(_INT, _INT))


def _nonnegative(magnitude):
    return _app("Int.nonneg", magnitude)


def _fold(base, step, rank):
    return _app("program.Nat.foldInt", base, step, rank)


def _rec(base, step, index):
    return _app("program.Int.rec", base, step, index)


def _recursor_definitions():
    return [
        _curried_definition("program.Int.index", (_INT,), _NAT, lambda i: _int_cases(
            _NAT, _rank, lambda _: _ZERO, i,
        )),
        _curried_definition("program.Int.rec", (_INT, _STEP, _INT), _INT, lambda base, step, i: _fold(
            base, step, _app("program.Int.index", i),
        )),
    ]


def _fold_transport():
    def premises(rank, next_rank, m):
        return _eq(_NAT, _succ(rank), next_rank), _eq(_MAGNITUDE, _from_nat(rank), m)

    def claim(base, step, rank, next_rank, m):
        return _eq(_INT, _fold(base, step, next_rank), _app(step, _nonnegative(m), _fold(base, step, rank)))

    def proof(base, step, rank, next_rank, m, successor, inverse):
        at_right = _transport(
            _MAGNITUDE, _from_nat(rank), m, inverse,
            lambda x: claim(base, step, rank, _succ(rank), x), _refl(_INT, _fold(base, step, _succ(rank))),
        )
        return _transport(_NAT, _succ(rank), next_rank, successor,
                          lambda k: claim(base, step, rank, k, m), at_right)

    return _theorem(
        "program.Nat.foldTransport",
        _pi(_INT, lambda base: _pi(_STEP, lambda step: _pi(_NAT, lambda rank: _pi(_NAT, lambda next_rank:
            _pi(_MAGNITUDE, lambda m: _arrow(premises(rank, next_rank, m)[0],
                _arrow(premises(rank, next_rank, m)[1], claim(base, step, rank, next_rank, m)))),
        )))),
        _lambda(_INT, lambda base: _lambda(_STEP, lambda step: _lambda(_NAT, lambda rank: _lambda(_NAT, lambda next_rank:
            _lambda(_MAGNITUDE, lambda m: _lambda(premises(rank, next_rank, m)[0], lambda successor:
                _lambda(premises(rank, next_rank, m)[1], lambda inverse: proof(base, step, rank, next_rank, m, successor, inverse)),
            )),
        )))),
    )


def _magnitude_step():
    def claim(base, step, m):
        return _eq(_INT, _fold(base, step, _rank(_mag_succ(m))),
                   _app(step, _nonnegative(m), _fold(base, step, _rank(m))))

    def proof(base, step, m):
        rank = _rank(m)
        left, right = _rank(_mag_succ(m)), _succ(rank)
        return _app("program.Nat.foldTransport", base, step, rank, left, m,
                    _symm(_NAT, left, right, _app("program.Magnitude.rankSuccessor", m)),
                    _app("program.Magnitude.rankInverse", m))

    return _theorem(
        "program.Magnitude.foldStep",
        _pi(_INT, lambda base: _pi(_STEP, lambda step: _pi(_MAGNITUDE, lambda m: claim(base, step, m)))),
        _lambda(_INT, lambda base: _lambda(_STEP, lambda step: _lambda(_MAGNITUDE, lambda m: proof(base, step, m)))),
    )


def _recursor_step():
    from .arithmetic_order import _EMPTY, _absurd, _int_le

    zero = _int_literal(0)

    def equation(base, step, n):
        return _eq(_INT, _rec(base, step, _app("Int.succ", n)), _app(step, n, _rec(base, step, n)))

    def claim(base, step, n):
        return _arrow(_int_le(zero, n), equation(base, step, n))

    def proof(base, step, n):
        return _app(
            "Int.rec0", _lambda(_INT, lambda i: claim(base, step, i)),
            _lambda(_MAGNITUDE, lambda m: _lambda(_int_le(zero, _nonnegative(m)), lambda _: _app(
                "program.Magnitude.foldStep", base, step, m,
            ))),
            _lambda(_MAGNITUDE, lambda m: _lambda(_EMPTY, lambda bad: _absurd(
                equation(base, step, _app("Int.negSucc", m)), bad,
            ))), n,
        )

    return _theorem(
        "program.Int.recStep",
        _pi(_INT, lambda base: _pi(_STEP, lambda step: _pi(_INT, lambda n: claim(base, step, n)))),
        _lambda(_INT, lambda base: _lambda(_STEP, lambda step: _lambda(_INT, lambda n: proof(base, step, n)))),
    )


def _recursion_declarations():
    return [
        *_recursion_index_declarations(),
        _curried_definition("program.Nat.foldInt", (_INT, _STEP, _NAT), _INT, lambda base, step, rank: _nat_rec(
            _INT, base, _lambda(_NAT, lambda i: _lambda(_INT, lambda previous: _app(
                step, _nonnegative(_from_nat(i)), previous,
            ))), rank,
        )),
        *_recursor_definitions(),
        _fold_transport(),
        _magnitude_step(),
        _recursor_step(),
    ]
