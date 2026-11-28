"""Structural equations for the canonical compact-integer sequences."""

from .arithmetic import _app, _lambda, _pi, _theorem
from .arithmetic_compact import _INT, _MAGNITUDE, _curried_definition
from .arithmetic_induction import _eq, _refl, _transport
from .sequence import _SEQ, _seq_rec


def _advance(xs, start):
    """Advance a compact magnitude by one successor per element of xs."""
    return _seq_rec(
        _MAGNITUDE, start,
        _lambda(_INT, lambda _: _lambda(_SEQ, lambda _: _lambda(
            _MAGNITUDE, lambda count: _app("Magnitude.succ", count),
        ))),
        xs,
    )


def _concat_induction(xs, motive, base, step):
    return _app(
        "Seq.rec0", _lambda(_SEQ, motive), base,
        _lambda(_INT, lambda head: _lambda(_SEQ, lambda tail: _lambda(
            motive(tail), lambda ih: step(head, tail, ih),
        ))),
        xs,
    )


def _concat_magnitude_length():
    def length(xs):
        return _app("Seq.magnitudeLen", xs)

    def claim(xs, ys):
        return _eq(_MAGNITUDE, length(_app("Seq.concat", xs, ys)), _app("Seq.advance", xs, length(ys)))

    def proof(xs, ys):
        def step(_, tail, ih):
            previous = length(_app("Seq.concat", tail, ys))
            next_length = _app("Magnitude.succ", previous)
            return _transport(
                _MAGNITUDE, previous, _app("Seq.advance", tail, length(ys)), ih,
                lambda n: _eq(_MAGNITUDE, next_length, _app("Magnitude.succ", n)),
                _refl(_MAGNITUDE, next_length),
            )

        return _concat_induction(xs, lambda prefix: claim(prefix, ys), _refl(_MAGNITUDE, length(ys)), step)

    return _theorem(
        "Seq.concatMagnitudeLength",
        _pi(_SEQ, lambda xs: _pi(_SEQ, lambda ys: claim(xs, ys))),
        _lambda(_SEQ, lambda xs: _lambda(_SEQ, lambda ys: proof(xs, ys))),
    )


def _concat_nth_advance():
    def nth(xs, n):
        return _app("Seq.nth", xs, _app("Int.nonneg", n))

    def claim(xs, ys, i):
        return _eq(_INT, nth(_app("Seq.concat", xs, ys), _app("Seq.advance", xs, i)), nth(ys, i))

    def proof(xs, ys, i):
        def step(head, tail, ih):
            suffix = _app("Seq.concat", tail, ys)
            offset = _app("Seq.advance", tail, i)
            actual = nth(_app("Seq.cons", head, suffix), _app("Magnitude.succ", offset))
            return _transport(
                _INT, nth(suffix, offset), nth(ys, i), ih,
                lambda value: _eq(_INT, actual, value),
                _app("Seq.nthConsSucc", head, suffix, offset),
            )

        return _concat_induction(xs, lambda prefix: claim(prefix, ys, i), _refl(_INT, nth(ys, i)), step)

    return _theorem(
        "Seq.concatNthAdvance",
        _pi(_SEQ, lambda xs: _pi(_SEQ, lambda ys: _pi(_MAGNITUDE, lambda i: claim(xs, ys, i)))),
        _lambda(_SEQ, lambda xs: _lambda(_SEQ, lambda ys: _lambda(_MAGNITUDE, lambda i: proof(xs, ys, i)))),
    )


def _sequence_structural_law_declarations():
    """Append after the canonical sequence declarations and their step equations."""
    return [
        _curried_definition("Seq.advance", (_SEQ, _MAGNITUDE), _MAGNITUDE, _advance),
        _concat_magnitude_length(),
        _concat_nth_advance(),
    ]
