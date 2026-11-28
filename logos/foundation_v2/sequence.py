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
