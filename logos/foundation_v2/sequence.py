"""Ordered v2 declarations for finite sequences of compact integers."""

from .arithmetic import _app, _arrow, _definition, _global, _inductive, _lambda, _pi, _theorem, _universe
from .arithmetic_compact import (
    _INT, _MAGNITUDE, _curried_definition, _int_cases, _int_literal, _magnitude_cases, _magnitude_literal,
)
from .arithmetic_order import _int_le, _int_lt

_SEQ = _global("Seq")


def _seq_rec(result, nil, cons, xs):
    return _app("Seq.rec0", _lambda(_SEQ, lambda _: result), nil, cons, xs)


def _seq_magnitude_length(xs):
    return _seq_rec(
        _MAGNITUDE, _magnitude_literal(0),
        _lambda(_INT, lambda _: _lambda(_SEQ, lambda _: _lambda(
            _MAGNITUDE, lambda length: _app("Magnitude.succ", length),
        ))),
        xs,
    )


def _seq_nth_magnitude(xs):
    reader = _arrow(_MAGNITUDE, _INT)
    zero = _int_literal(0)

    def cons(head):
        return _lambda(_SEQ, lambda _: _lambda(
            reader, lambda read_tail: _lambda(
                _MAGNITUDE, lambda i: _magnitude_cases(
                    _INT, head, lambda k: _app(read_tail, _app("Positive.pred", k)), i,
                )
            )
        ))

    return _seq_rec(reader, _lambda(_MAGNITUDE, lambda _: zero), _lambda(_INT, cons), xs)


def _seq_nth(xs, i):
    # The function has a zero default outside the source-level index bounds.
    return _int_cases(
        _INT, lambda n: _app("Seq.nthMagnitude", xs, n), lambda _: _int_literal(0), i,
    )


def _concat(xs, ys):
    return _seq_rec(
        _SEQ, ys,
        _lambda(_INT, lambda head: _lambda(_SEQ, lambda _: _lambda(
            _SEQ, lambda tail: _app("Seq.cons", head, tail),
        ))), xs,
    )


def _seq_counted(xs, n, *, take):
    transform = _arrow(_MAGNITUDE, _SEQ)

    def cons(head):
        def tail(rest):
            def recur(previous):
                return _lambda(_MAGNITUDE, lambda count: _magnitude_cases(
                    _SEQ, _global("Seq.nil") if take else _app("Seq.cons", head, rest),
                    lambda p: _app(
                        "Seq.cons", head, _app(previous, _app("Positive.pred", p)),
                    ) if take else _app(previous, _app("Positive.pred", p)),
                    count,
                ))

            return _lambda(transform, recur)
        return _lambda(_SEQ, tail)

    return _app(_seq_rec(
        transform, _lambda(_MAGNITUDE, lambda _: _global("Seq.nil")),
        _lambda(_INT, cons), xs,
    ), n)


def _slice(xs, lo, hi):
    # The checked v1 operations only use slices under 0 <= lo <= hi <= len(xs).
    empty = _global("Seq.nil")
    return _int_cases(
        _SEQ,
        lambda lower: _int_cases(
            _SEQ,
            lambda count: _app("Seq.take", _app("Seq.drop", xs, lower), count),
            lambda _: empty, _app("Int.sub", hi, lo),
        ),
        lambda _: empty, lo,
    )


def _sorted(xs):
    return _pi(_INT, lambda i: _pi(_INT, lambda j: _pi(
        _int_le(_int_literal(0), i), lambda _: _pi(
            _int_le(i, j), lambda _: _pi(
                _int_lt(j, _app("Seq.len", xs)), lambda _: _int_le(
                    _app("Seq.nth", xs, i), _app("Seq.nth", xs, j),
                ),
            ),
        ),
    )))


def _sorted_elim():
    def claim(xs):
        return _pi(_INT, lambda i: _pi(_INT, lambda j: _pi(
            _app("Seq.sorted", xs), lambda _: _pi(
                _int_le(_int_literal(0), i), lambda _: _pi(
                    _int_le(i, j), lambda _: _pi(
                        _int_lt(j, _app("Seq.len", xs)), lambda _: _int_le(
                            _app("Seq.nth", xs, i), _app("Seq.nth", xs, j),
                        ),
                    ),
                ),
            ),
        )))

    return _theorem(
        "sorted_elim", _pi(_SEQ, claim),
        _lambda(_SEQ, lambda xs: _lambda(_INT, lambda i: _lambda(_INT, lambda j: _lambda(
            _app("Seq.sorted", xs), lambda sorted_: _app(sorted_, i, j),
        )))),
    )


def _seq_literal(values):
    result = _global("Seq.nil")
    for value in reversed(values):
        result = _app("Seq.cons", _int_literal(value), result)
    return result


def _sequence_declarations():
    return [
        _inductive("Seq", [
            ("Seq.nil", (), ()),
            ("Seq.cons", (_INT, _SEQ), ()),
        ], eliminators=(0, 1)),
        _definition(
            "Seq.magnitudeLen", _arrow(_SEQ, _MAGNITUDE),
            _lambda(_SEQ, _seq_magnitude_length),
        ),
        _definition(
            "Seq.len", _arrow(_SEQ, _INT),
            _lambda(_SEQ, lambda xs: _app("Int.nonneg", _app("Seq.magnitudeLen", xs))),
        ),
        _definition(
            "Seq.nthMagnitude", _arrow(_SEQ, _arrow(_MAGNITUDE, _INT)),
            _lambda(_SEQ, _seq_nth_magnitude),
        ),
        _definition(
            "Seq.nth", _arrow(_SEQ, _arrow(_INT, _INT)),
            _lambda(_SEQ, lambda xs: _lambda(_INT, lambda i: _seq_nth(xs, i))),
        ),
        _definition(
            "Seq.singleton", _arrow(_INT, _SEQ),
            _lambda(_INT, lambda value: _app("Seq.cons", value, _global("Seq.nil"))),
        ),
        _curried_definition("Seq.concat", (_SEQ, _SEQ), _SEQ, _concat),
        _curried_definition(
            "Seq.take", (_SEQ, _MAGNITUDE), _SEQ, lambda xs, n: _seq_counted(xs, n, take=True),
        ),
        _curried_definition(
            "Seq.drop", (_SEQ, _MAGNITUDE), _SEQ, lambda xs, n: _seq_counted(xs, n, take=False),
        ),
        _curried_definition("Seq.slice", (_SEQ, _INT, _INT), _SEQ, _slice),
        _definition("Seq.sorted", _arrow(_SEQ, _universe()), _lambda(_SEQ, _sorted)),
        _theorem(
            "length_nonneg",
            _pi(_SEQ, lambda xs: _int_le(_int_literal(0), _app("Seq.len", xs))),
            _lambda(_SEQ, lambda xs: _app("Int.zeroLeNonnegative", _app("Seq.magnitudeLen", xs))),
        ),
        _sorted_elim(),
    ]



def _sequence_equality_declarations():
    from .arithmetic_equality import _int_eq

    def lemma(identifier, statement, equals):
        return _theorem(
            identifier, _pi(_INT, statement),
            _lambda(_INT, lambda n: _app("logic.Eq.0.refl", _INT, equals(n))),
        )

    zero = _int_literal(0)
    one = _int_literal(1)
    return [
        _theorem(
            "seq_empty_len", _int_eq(_app("Seq.len", _global("Seq.nil")), zero),
            _app("logic.Eq.0.refl", _INT, zero),
        ),
        lemma(
            "seq_singleton_len",
            lambda n: _int_eq(_app("Seq.len", _app("Seq.singleton", n)), one),
            lambda _: one,
        ),
        lemma(
            "seq_singleton_at",
            lambda n: _int_eq(_app("Seq.nth", _app("Seq.singleton", n), zero), n),
            lambda n: n,
        ),
    ]


def _sequence_step_declarations():
    from .arithmetic_compact import _positive
    from .arithmetic_induction import _eq, _refl, _transport

    def bind(make, body):
        return make(_INT, lambda head: make(_SEQ, lambda tail: body(head, tail)))

    def cons(head, tail):
        return _app("Seq.cons", head, tail)

    def length(tail):
        return _app("Int.add", _app("Seq.len", tail), _int_literal(1))

    def compare_for_magnitude(identifier, carrier, left, right):
        def claim(head, tail, m):
            return _eq(carrier, left(head, tail, m), right(head, tail, m))

        def prove(head, tail, m):
            def at(value):
                return claim(head, tail, value)

            def on_positive(p):
                original = _positive(p)
                preceding = _app("Positive.pred", _app("Positive.succ", p))
                return _transport(
                    _MAGNITUDE, preceding, original, _app("Positive.predSucc", p),
                    lambda value: _eq(
                        carrier, left(head, tail, original), right(head, tail, value),
                    ),
                    _refl(carrier, left(head, tail, original)),
                )

            return _app(
                "Magnitude.rec0", _lambda(_MAGNITUDE, at),
                _refl(carrier, right(head, tail, _magnitude_literal(0))),
                _lambda(_global("Positive"), on_positive), m,
            )

        return _theorem(
            identifier,
            bind(_pi, lambda head, tail: _pi(_MAGNITUDE, lambda m: claim(head, tail, m))),
            bind(_lambda, lambda head, tail: _lambda(_MAGNITUDE, lambda m: prove(head, tail, m))),
        )

    def next_magnitude(m):
        return _app("Magnitude.succ", m)

    return [
        _theorem(
            "Seq.lenCons",
            bind(_pi, lambda head, tail: _eq(_INT, _app("Seq.len", cons(head, tail)), length(tail))),
            bind(_lambda, lambda _, tail: _refl(_INT, length(tail))),
        ),
        compare_for_magnitude(
            "Seq.nthConsSucc", _INT,
            lambda head, tail, m: _app("Seq.nth", cons(head, tail), _app("Int.nonneg", next_magnitude(m))),
            lambda _, tail, m: _app("Seq.nth", tail, _app("Int.nonneg", m)),
        ),
        compare_for_magnitude(
            "Seq.takeConsSucc", _SEQ,
            lambda head, tail, m: _app("Seq.take", cons(head, tail), next_magnitude(m)),
            lambda head, tail, m: cons(head, _app("Seq.take", tail, m)),
        ),
        compare_for_magnitude(
            "Seq.dropConsSucc", _SEQ,
            lambda head, tail, m: _app("Seq.drop", cons(head, tail), next_magnitude(m)),
            lambda _, tail, m: _app("Seq.drop", tail, m),
        ),
    ]


def _sequence_concat_boundary_declarations():
    from .arithmetic_induction import _eq, _refl, _transport

    nil = _global("Seq.nil")
    zero = _magnitude_literal(0)

    def magnitude_length(xs):
        return _app("Seq.magnitudeLen", xs)

    def append(xs, ys):
        return _app("Seq.concat", xs, ys)

    def take(xs, n):
        return _app("Seq.take", xs, n)

    def drop(xs, n):
        return _app("Seq.drop", xs, n)

    def nth(xs, n):
        return _app("Seq.nth", xs, _app("Int.nonneg", n))

    def cons(head, xs):
        return _app("Seq.cons", head, xs)

    def zero_count(identifier, operation, result):
        def claim(xs):
            return _eq(_SEQ, operation(xs, zero), result(xs))

        return _theorem(
            identifier, _pi(_SEQ, claim),
            _lambda(_SEQ, lambda xs: _app(
                "Seq.rec0", _lambda(_SEQ, claim), _refl(_SEQ, nil),
                _lambda(_INT, lambda head: _lambda(_SEQ, lambda tail: _lambda(
                    claim(tail), lambda _: _refl(_SEQ, result(cons(head, tail))),
                ))),
                xs,
            )),
        )

    def boundary(identifier, carrier, operation, expected, on_nil, cons_law, extend):
        def claim(xs, ys):
            return _eq(carrier, operation(append(xs, ys), magnitude_length(xs)), expected(xs, ys))

        def proof(xs, ys):
            def motive(prefix):
                return claim(prefix, ys)

            def step(head, tail, ih):
                previous = operation(append(tail, ys), magnitude_length(tail))
                return _transport(
                    carrier, previous, expected(tail, ys), ih,
                    lambda value: _eq(
                        carrier,
                        operation(append(cons(head, tail), ys), magnitude_length(cons(head, tail))),
                        extend(head, value),
                    ),
                    _app(cons_law, head, append(tail, ys), magnitude_length(tail)),
                )

            return _app(
                "Seq.rec0", _lambda(_SEQ, motive), on_nil(ys),
                _lambda(_INT, lambda head: _lambda(_SEQ, lambda tail: _lambda(
                    motive(tail), lambda ih: step(head, tail, ih),
                ))),
                xs,
            )

        return _theorem(
            identifier, _pi(_SEQ, lambda xs: _pi(_SEQ, lambda ys: claim(xs, ys))),
            _lambda(_SEQ, lambda xs: _lambda(_SEQ, lambda ys: proof(xs, ys))),
        )

    def slice_prefix(xs, ys):
        return _app("Seq.slice", append(xs, ys), _int_literal(0), _app("Seq.len", xs))

    def slice_prefix_claim(xs, ys):
        return _eq(_SEQ, slice_prefix(xs, ys), xs)

    def slice_prefix_proof(xs, ys):
        joined = append(xs, ys)
        at_zero = drop(joined, zero)
        return _transport(
            _SEQ, joined, at_zero,
            _app("Seq.eqSymm", at_zero, joined, _app("Seq.dropZero", joined)),
            lambda input_: _eq(_SEQ, take(input_, magnitude_length(xs)), xs),
            _app("Seq.concatTakePrefix", xs, ys),
        )

    def symmetry(a, b):
        return _arrow(_eq(_SEQ, a, b), _eq(_SEQ, b, a))

    return [
        zero_count("Seq.takeZero", take, lambda _: nil),
        zero_count("Seq.dropZero", drop, lambda xs: xs),
        boundary(
            "Seq.concatNthBoundary", _INT, nth, lambda _, ys: nth(ys, zero),
            lambda ys: _refl(_INT, nth(ys, zero)), "Seq.nthConsSucc", lambda _, value: value,
        ),
        boundary(
            "Seq.concatTakePrefix", _SEQ, take, lambda xs, _: xs,
            lambda ys: _app("Seq.takeZero", ys), "Seq.takeConsSucc", cons,
        ),
        boundary(
            "Seq.concatDropPrefix", _SEQ, drop, lambda _, ys: ys,
            lambda ys: _app("Seq.dropZero", ys), "Seq.dropConsSucc", lambda _, value: value,
        ),
        _theorem(
            "Seq.eqSymm", _pi(_SEQ, lambda a: _pi(_SEQ, lambda b: symmetry(a, b))),
            _lambda(_SEQ, lambda a: _lambda(_SEQ, lambda b: _lambda(
                _eq(_SEQ, a, b), lambda equality: _transport(
                    _SEQ, a, b, equality, lambda x: _eq(_SEQ, x, a), _refl(_SEQ, a),
                ),
            ))),
        ),
        _theorem(
            "Seq.concatSlicePrefix",
            _pi(_SEQ, lambda xs: _pi(_SEQ, lambda ys: slice_prefix_claim(xs, ys))),
            _lambda(_SEQ, lambda xs: _lambda(_SEQ, lambda ys: slice_prefix_proof(xs, ys))),
        ),
    ]


def _sequence_singleton_concat_length_declarations():
    from .arithmetic_induction import _eq, _refl, _transport

    def length(xs):
        return _app("Seq.len", xs)

    def singleton(value):
        return _app("Seq.singleton", value)

    def claim(xs, ys):
        return _eq(_INT, length(_app("Seq.concat", xs, ys)), _app("Int.add", length(xs), length(ys)))

    def append_singleton(xs, value):
        tail = singleton(value)

        def motive(prefix):
            return claim(prefix, tail)

        def step(head, rest, ih):
            previous = length(_app("Seq.concat", rest, tail))
            next_length = _app("Int.succ", previous)
            return _transport(
                _INT, previous, _app("Int.add", length(rest), _int_literal(1)), ih,
                lambda n: _eq(_INT, next_length, _app("Int.succ", n)),
                _refl(_INT, next_length),
            )

        return _app(
            "Seq.rec0", _lambda(_SEQ, motive), _refl(_INT, _int_literal(1)),
            _lambda(_INT, lambda head: _lambda(_SEQ, lambda rest: _lambda(
                motive(rest), lambda ih: step(head, rest, ih),
            ))),
            xs,
        )

    return [
        _theorem(
            "Seq.concatLengthRightSingleton",
            _pi(_SEQ, lambda xs: _pi(_INT, lambda value: claim(xs, singleton(value)))),
            _lambda(_SEQ, lambda xs: _lambda(_INT, lambda value: append_singleton(xs, value))),
        ),
    ]
