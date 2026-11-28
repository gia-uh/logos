"""Ordered v2 declarations for finite sequences of integers."""

from .arithmetic import (
    _INT, _NAT, _ZERO, _app, _arrow, _definition, _global, _inductive,
    _int_cases, _int_literal, _lambda, _nat_cases, _nonneg, _succ,
)

_SEQ = _global("Seq")


def _seq_rec(result, nil, cons, xs):
    return _app("Seq.rec0", _lambda(_SEQ, lambda _: result), nil, cons, xs)


def _seq_length(xs):
    return _nonneg(_seq_rec(
        _NAT, _ZERO,
        _lambda(_INT, lambda _: _lambda(_SEQ, lambda _: _lambda(_NAT, _succ))),
        xs,
    ))


def _seq_nth_nat(xs):
    reader = _arrow(_NAT, _INT)
    zero = _int_literal(0)

    def cons(head):
        return _lambda(_SEQ, lambda _: _lambda(
            reader, lambda read_tail: _lambda(
                _NAT, lambda i: _nat_cases(
                    _INT, head, lambda k: _app(read_tail, k), i,
                )
            )
        ))

    return _seq_rec(reader, _lambda(_NAT, lambda _: zero), _lambda(_INT, cons), xs)


def _seq_nth(xs, i):
    # Legacy indexed theorems establish bounds before using a sequence read.
    # The mathematical function has a zero default outside those bounds.
    return _int_cases(
        _INT, lambda n: _app("Seq.nthNat", xs, n), lambda _: _int_literal(0), i,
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
        _definition("Seq.len", _arrow(_SEQ, _INT), _lambda(_SEQ, _seq_length)),
        _definition(
            "Seq.nthNat", _arrow(_SEQ, _arrow(_NAT, _INT)),
            _lambda(_SEQ, _seq_nth_nat),
        ),
        _definition(
            "Seq.nth", _arrow(_SEQ, _arrow(_INT, _INT)),
            _lambda(_SEQ, lambda xs: _lambda(_INT, lambda i: _seq_nth(xs, i))),
        ),
    ]
