"""Structural equations for the canonical compact-integer sequences."""

from .arithmetic import _app, _arrow, _global, _lambda, _pi, _theorem
from .arithmetic_compact import _INT, _MAGNITUDE, _POSITIVE, _curried_definition, _int_literal, _magnitude_literal, _positive
from .arithmetic_induction import _eq, _refl, _transport
from .arithmetic_order import _absurd, _int_le, _int_lt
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


def _sequence_induction(xs, motive, base, step):
    return _app(
        "Seq.rec0", _lambda(_SEQ, motive), base,
        _lambda(_INT, lambda head: _lambda(_SEQ, lambda tail: _lambda(
            motive(tail), lambda ih: step(head, tail, ih),
        ))),
        xs,
    )


def _advance_fold():
    zero = _magnitude_literal(0)
    function = _arrow(_MAGNITUDE, _MAGNITUDE)

    def size(xs):
        return _app("Seq.magnitudeLen", xs)

    def advance(xs, count):
        return _app("Seq.advance", xs, count)

    def succ(count):
        return _app("Magnitude.succ", count)

    def seed(count, f):
        return _eq(_MAGNITUDE, count, _app(f, zero))

    def grows(f):
        return _pi(_MAGNITUDE, lambda n: _eq(_MAGNITUDE, succ(_app(f, n)), _app(f, succ(n))))

    def claim(xs, count, f):
        return _eq(_MAGNITUDE, advance(xs, count), _app(f, size(xs)))

    def bind(binder, body):
        return binder(_SEQ, lambda xs: binder(_MAGNITUDE, lambda count: binder(
            function, lambda f: binder(seed(count, f), lambda base: binder(
                grows(f), lambda step: body(xs, count, f, base, step),
            )),
        )))

    def proof(xs, count, f, base, grows_by_successor):
        def step(head, tail, ih):
            previous = advance(tail, count)
            tail_value = _app(f, size(tail))
            next_value = succ(previous)
            lifted = _transport(
                _MAGNITUDE, previous, tail_value, ih,
                lambda n: _eq(_MAGNITUDE, next_value, succ(n)), _refl(_MAGNITUDE, next_value),
            )
            return _transport(
                _MAGNITUDE, succ(tail_value), _app(f, size(_app("Seq.cons", head, tail))),
                _app(grows_by_successor, size(tail)),
                lambda n: _eq(_MAGNITUDE, next_value, n), lifted,
            )

        return _sequence_induction(xs, lambda prefix: claim(prefix, count, f), base, step)

    return _theorem(
        "Seq.advanceFold", bind(_pi, lambda xs, count, f, _base, _step: claim(xs, count, f)),
        bind(_lambda, proof),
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

        return _sequence_induction(xs, lambda prefix: claim(prefix, ys), _refl(_MAGNITUDE, length(ys)), step)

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

        return _sequence_induction(xs, lambda prefix: claim(prefix, ys, i), _refl(_INT, nth(ys, i)), step)

    return _theorem(
        "Seq.concatNthAdvance",
        _pi(_SEQ, lambda xs: _pi(_SEQ, lambda ys: _pi(_MAGNITUDE, lambda i: claim(xs, ys, i)))),
        _lambda(_SEQ, lambda xs: _lambda(_SEQ, lambda ys: _lambda(_MAGNITUDE, lambda i: proof(xs, ys, i)))),
    )


def _take_drop():
    nil = _global("Seq.nil")

    def rejoin(xs, n):
        return _app("Seq.concat", _app("Seq.take", xs, n), _app("Seq.drop", xs, n))

    def claim(xs, n):
        return _eq(_SEQ, rejoin(xs, n), xs)

    def motive(xs):
        return _pi(_MAGNITUDE, lambda n: claim(xs, n))

    def step(head, tail, ih):
        xs = _app("Seq.cons", head, tail)

        def on_positive(p):
            n = _app("Positive.pred", p)
            return _transport(
                _SEQ, rejoin(tail, n), tail, _app(ih, n),
                lambda rest: _eq(_SEQ, rejoin(xs, _positive(p)), _app("Seq.cons", head, rest)),
                _refl(_SEQ, rejoin(xs, _positive(p))),
            )

        return _lambda(_MAGNITUDE, lambda n: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, lambda k: claim(xs, k)),
            _refl(_SEQ, xs), _lambda(_POSITIVE, on_positive), n,
        ))

    return _theorem(
        "Seq.takeDrop", _pi(_SEQ, motive),
        _lambda(_SEQ, lambda xs: _sequence_induction(
            xs, motive, _lambda(_MAGNITUDE, lambda _: _refl(_SEQ, nil)), step,
        )),
    )


def _drop_nth_advance():
    def bind(binder, body):
        return binder(_SEQ, lambda xs: binder(_MAGNITUDE, lambda n: binder(
            _MAGNITUDE, lambda i: body(xs, n, i),
        )))

    def nth(xs, i):
        return _app("Seq.nth", xs, _app("Int.nonneg", i))

    def parts(xs, n, i):
        prefix, suffix = _app("Seq.take", xs, n), _app("Seq.drop", xs, n)
        return prefix, suffix, _app("Seq.advance", prefix, i)

    def claim(xs, n, i):
        _, suffix, offset = parts(xs, n, i)
        return _eq(_INT, nth(xs, offset), nth(suffix, i))

    def proof(xs, n, i):
        prefix, suffix, offset = parts(xs, n, i)
        return _transport(
            _SEQ, _app("Seq.concat", prefix, suffix), xs, _app("Seq.takeDrop", xs, n),
            lambda joined: _eq(_INT, nth(joined, offset), nth(suffix, i)),
            _app("Seq.concatNthAdvance", prefix, suffix, i),
        )

    return _theorem("Seq.dropNthAdvance", bind(_pi, claim), bind(_lambda, proof))


def _concat_left_at_zero():
    zero = _int_literal(0)
    nil = _global("Seq.nil")
    nonnegative = _int_le(zero, zero)

    def bounded(xs):
        return _int_lt(zero, _app("Seq.len", xs))

    def bounds(xs):
        return _app("logic.And.0.0", nonnegative, bounded(xs))

    def equation(xs, ys):
        return _eq(_INT, _app("Seq.nth", _app("Seq.concat", xs, ys), zero), _app("Seq.nth", xs, zero))

    def claim(xs, ys):
        return _app("logic.Implies.0.0", bounds(xs), equation(xs, ys))

    def proof(xs, ys):
        def empty(hypotheses):
            bound = _app(
                "logic.And.0.0.elim.0", nonnegative, bounded(nil),
                _lambda(bounds(nil), lambda _: bounded(nil)),
                _lambda(nonnegative, lambda _: _lambda(bounded(nil), lambda h: h)), hypotheses,
            )
            return _absurd(equation(nil, ys), bound)

        def step(head, tail, _):
            return _lambda(bounds(_app("Seq.cons", head, tail)), lambda _: _refl(_INT, head))

        return _sequence_induction(xs, lambda prefix: claim(prefix, ys), _lambda(bounds(nil), empty), step)

    return _theorem(
        "Seq.concatLeftAtZero", _pi(_SEQ, lambda xs: _pi(_SEQ, lambda ys: claim(xs, ys))),
        _lambda(_SEQ, lambda xs: _lambda(_SEQ, lambda ys: proof(xs, ys))),
    )


def _concat_length_left_singleton():
    from .arithmetic_addition import _prove_add_one_nonnegative

    # Build the shared proof term here to stay within the cumulative work cap.
    def bind(binder, body):
        return binder(_INT, lambda head: binder(_SEQ, lambda ys: body(head, ys)))

    def claim(head, ys):
        xs = _app("Seq.singleton", head)
        return _eq(
            _INT, _app("Seq.len", _app("Seq.concat", xs, ys)),
            _app("Int.add", _app("Seq.len", xs), _app("Seq.len", ys)),
        )

    return _theorem(
        "Seq.concatLengthLeftSingleton", bind(_pi, claim),
        bind(_lambda, lambda _, ys: _prove_add_one_nonnegative(_app("Seq.magnitudeLen", ys))),
    )


def _take_full_length():
    nil = _global("Seq.nil")

    def size(xs):
        return _app("Seq.magnitudeLen", xs)

    def take(xs):
        return _app("Seq.take", xs, size(xs))

    def claim(xs):
        return _eq(_SEQ, take(xs), xs)

    def proof(xs):
        def step(head, tail, ih):
            cons = _app("Seq.cons", head, tail)
            return _transport(
                _SEQ, take(tail), tail, ih,
                lambda suffix: _eq(_SEQ, take(cons), _app("Seq.cons", head, suffix)),
                _app("Seq.takeConsSucc", head, tail, size(tail)),
            )

        return _sequence_induction(xs, claim, _refl(_SEQ, nil), step)

    return _theorem("Seq.takeFullLength", _pi(_SEQ, claim), _lambda(_SEQ, proof))


def _slice_length_whole():
    zero = _int_literal(0)
    zero_magnitude = _magnitude_literal(0)

    def length(xs):
        return _app("Seq.len", xs)

    def bounds(xs):
        both = _app("logic.And.0.0", _int_le(zero, zero), _int_le(zero, length(xs)))
        return _app("logic.And.0.0", both, _int_le(length(xs), length(xs)))

    def equation(xs):
        return _eq(
            _INT, length(_app("Seq.slice", xs, zero, length(xs))),
            _app("Int.sub", length(xs), zero),
        )

    def proof(xs):
        count = _app("Seq.magnitudeLen", xs)
        dropped = _app("Seq.drop", xs, zero_magnitude)
        sliced = _app("Seq.slice", xs, zero, length(xs))
        same = _transport(
            _SEQ, dropped, xs, _app("Seq.dropZero", xs),
            lambda input_: _eq(_SEQ, sliced, _app("Seq.take", input_, count)),
            _refl(_SEQ, sliced),
        )
        taken = _app("Seq.take", xs, count)
        complete = _transport(
            _SEQ, taken, xs, _app("Seq.takeFullLength", xs), lambda rest: _eq(_SEQ, sliced, rest), same,
        )
        return _transport(
            _SEQ, sliced, xs, complete,
            lambda suffix: _eq(_INT, length(sliced), length(suffix)),
            _refl(_INT, length(sliced)),
        )

    return _theorem(
        "Seq.sliceLengthWhole",
        _pi(_SEQ, lambda xs: _app("logic.Implies.0.0", bounds(xs), equation(xs))),
        _lambda(_SEQ, lambda xs: _lambda(bounds(xs), lambda _: proof(xs))),
    )


def _sequence_structural_law_declarations():
    """Append after canonical compact addition and sequence step declarations."""
    return [
        _curried_definition("Seq.advance", (_SEQ, _MAGNITUDE), _MAGNITUDE, _advance),
        _advance_fold(),
        _concat_magnitude_length(),
        _concat_nth_advance(),
        _take_drop(),
        _drop_nth_advance(),
        _concat_left_at_zero(),
        _concat_length_left_singleton(),
        _take_full_length(),
        _slice_length_whole(),
    ]
