"""Checked order facts for the functional merge loops.

The program engine has no introduction rule for the opaque ``Sorted`` atom.
These lemmas use the explicit bounded order contract

    ordered(n, xs) = forall i, j. 0 <= i < j < n -> xs[i] <= xs[j]

and prove the two append facts the merge loops need: appending one element to
an ordered prefix whose elements are below it, and concatenating two ordered
blocks separated by a cross bound.
"""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._prefix_fold import _linear_equality
from logos.expr import ForallNode, Lit, Var
from logos.sequence import _concat, _singleton, _slice, length, nth

_I = Var("order_i", int)
_J = Var("order_j", int)
_P = Var("prefix_p", int)
_Q = Var("suffix_q", int)


def ordered(n, xs):
    return ForallNode(
        _I,
        ForallNode(
            _J, ((Lit(0) <= _I) & (_I < _J) & (_J < n)) >> (nth(xs, _I) <= nth(xs, _J))
        ),
    )


def _prefix_bound(prefix, x):
    return ForallNode(
        _P, ((Lit(0) <= _P) & (_P < length(prefix))) >> (nth(prefix, _P) <= x)
    )


def _cross_bound(prefix, suffix):
    return ForallNode(
        _P,
        ((Lit(0) <= _P) & (_P < length(prefix)))
        >> ForallNode(
            _Q,
            ((Lit(0) <= _Q) & (_Q < length(suffix)))
            >> (nth(prefix, _P) <= nth(suffix, _Q)),
        ),
    )


def _not_negative(p, lower, variable):
    with p.negate(~(variable < 0)) as natural:
        natural.finish(p.linear(False, using=[natural.assumption, lower]))
    return natural.result


def _append_order():
    @logos.theorem
    def append_ordered(prefix: Seq, x: Int):
        return logos.chain(
            ordered(length(prefix), prefix),
            _prefix_bound(prefix, x),
            ordered(length(prefix) + Lit(1), _concat(prefix, _singleton(x))),
        )

    @append_ordered.proof
    def prove_append(p, prefix, x):
        invariant = p.assume(ordered(length(prefix), prefix))
        below = p.assume(_prefix_bound(prefix, x))
        joined = _concat(prefix, _singleton(x))
        with p.fix("p") as fixed_p:
            position = fixed_p.variable
            with p.fix("q") as fixed_q:
                later = fixed_q.variable
                bounds = p.assume(
                    (Lit(0) <= position) & (position < later)
                    & (later < length(prefix) + Lit(1))
                )
                position_nonnegative = bounds.left().left()
                ordered_pair = bounds.left().right()
                later_below = bounds.right()
                with p.cases(p.order("lt_decidable", position, length(prefix))) as cases:
                    with cases.left() as before:
                        position_in_prefix = p.linear(position < length(prefix), using=[before])
                        left_bounds = p.and_intro(
                            position_nonnegative, position_in_prefix,
                        )
                        left_at = p.order(
                            "seq_concat_left_at", prefix, _singleton(x), position,
                            using=[left_bounds],
                        )
                        with p.cases(p.order("lt_decidable", later, length(prefix))) as inner:
                            with inner.left() as later_before:
                                later_in_prefix = p.linear(later < length(prefix), using=[later_before])
                                zero_le_later = p.linear(
                                    Lit(0) <= later,
                                    using=[position_nonnegative, ordered_pair],
                                )
                                right_bounds = p.and_intro(
                                    zero_le_later, later_in_prefix,
                                )
                                right_at = p.order(
                                    "seq_concat_left_at", prefix, _singleton(x), later,
                                    using=[right_bounds],
                                )
                                ordered_bounds = p.and_intro(
                                    p.and_intro(position_nonnegative, ordered_pair),
                                    later_in_prefix,
                                )
                                pair = p.apply(invariant, position, later, ordered_bounds)
                                inner.finish(p.linear(
                                    p.goal, using=[pair, left_at, right_at],
                                ))
                            with inner.right() as later_not_before:
                                # later < length(joined) and not later < length(prefix)
                                # give later = length(prefix).
                                at_least = p.order("not_lt_le", later, length(prefix), using=[later_not_before])
                                below_one = p.linear(later < length(prefix) + Lit(1), using=[later_below])
                                at_most = p.order("lt_add_one_le", later, length(prefix), using=[below_one])
                                same = p.order("le_antisymm", later, length(prefix), using=[at_least, at_most])
                                prefix_element = p.apply(
                                    below, position,
                                    p.and_intro(position_nonnegative, position_in_prefix),
                                )
                                prefix_element = p.subst(prefix_element, p.symm(left_at))
                                index_zero = _linear_equality(p, later - length(prefix) == 0, same)
                                zero_nonnegative = p.linear(Lit(0) <= later - length(prefix), using=[same])
                                zero_below_one = p.linear(later - length(prefix) < Lit(1), using=[same])
                                singleton_length = p.order("seq_singleton_len", x)
                                below_singleton = p.subst(zero_below_one, p.symm(singleton_length))
                                right_at = p.order(
                                    "seq_concat_right_at", prefix, _singleton(x),
                                    later - length(prefix),
                                    using=[p.and_intro(zero_nonnegative, below_singleton)],
                                )
                                shift = _linear_equality(
                                    p, length(prefix) + (later - length(prefix)) == later,
                                )
                                right_at = p.subst(right_at, shift)
                                singleton_at = p.order("seq_singleton_at", x)
                                singleton_at = p.subst(singleton_at, p.symm(index_zero))
                                right_equality = p.trans(right_at, singleton_at)
                                inner.finish(p.linear(
                                    p.goal, using=[prefix_element, right_equality],
                                ))
                        cases.finish(inner.result)
                    with cases.right() as not_before:
                        # position >= length(prefix), position < later, later < length(prefix)+1
                        at_least = p.order("not_lt_le", position, length(prefix), using=[not_before])
                        later_bound = p.linear(later < length(prefix) + Lit(1), using=[later_below])
                        later_at_most = p.order("lt_add_one_le", later, length(prefix), using=[later_bound])
                        impossible = p.linear(False, using=[at_least, ordered_pair, later_at_most])
                        cases.finish(p.ex_falso(impossible))
                fixed_q.finish(cases.result)
            fixed_p.finish(fixed_q.result)
        return fixed_p.result

    return append_ordered


def _concat_order():
    @logos.theorem
    def concat_ordered(prefix: Seq, suffix: Seq):
        return logos.chain(
            ordered(length(prefix), prefix),
            ordered(length(suffix), suffix),
            _cross_bound(prefix, suffix),
            ordered(length(prefix) + length(suffix), _concat(prefix, suffix)),
        )

    @concat_ordered.proof
    def prove_concat(p, prefix, suffix):
        prefix_order = p.assume(ordered(length(prefix), prefix))
        suffix_order = p.assume(ordered(length(suffix), suffix))
        cross = p.assume(_cross_bound(prefix, suffix))
        joined = _concat(prefix, suffix)
        with p.fix("p") as fixed_p:
            position = fixed_p.variable
            with p.fix("q") as fixed_q:
                later = fixed_q.variable
                bounds = p.assume(
                    (Lit(0) <= position) & (position < later)
                    & (later < length(prefix) + length(suffix))
                )
                position_nonnegative = bounds.left().left()
                ordered_pair = bounds.left().right()
                later_bound = bounds.right()
                with p.cases(p.order("lt_decidable", position, length(prefix))) as cases:
                    with cases.left() as before:
                        position_in_prefix = p.linear(position < length(prefix), using=[before])
                        left_bounds = p.and_intro(position_nonnegative, position_in_prefix)
                        left_at = p.order(
                            "seq_concat_left_at", prefix, suffix, position,
                            using=[left_bounds],
                        )
                        with p.cases(p.order("lt_decidable", later, length(prefix))) as inner:
                            with inner.left() as later_before:
                                later_in_prefix = p.linear(later < length(prefix), using=[later_before])
                                zero_le_later = p.linear(
                                    Lit(0) <= later, using=[position_nonnegative, ordered_pair],
                                )
                                right_at = p.order(
                                    "seq_concat_left_at", prefix, suffix, later,
                                    using=[p.and_intro(zero_le_later, later_in_prefix)],
                                )
                                pair_bounds = p.and_intro(
                                    p.and_intro(position_nonnegative, ordered_pair),
                                    later_in_prefix,
                                )
                                pair = p.apply(prefix_order, position, later, pair_bounds)
                                inner.finish(p.linear(p.goal, using=[pair, left_at, right_at]))
                            with inner.right() as later_not_before:
                                # later >= length(prefix); its offset is in the suffix.
                                later_at_least = p.order(
                                    "not_lt_le", later, length(prefix), using=[later_not_before],
                                )
                                offset = later - length(prefix)
                                offset_nonnegative = p.linear(Lit(0) <= offset, using=[later_at_least])
                                offset_below = p.linear(
                                    offset < length(suffix), using=[later_bound],
                                )
                                right_at = p.order(
                                    "seq_concat_right_at", prefix, suffix, offset,
                                    using=[p.and_intro(offset_nonnegative, offset_below)],
                                )
                                shift = _linear_equality(
                                    p, length(prefix) + offset == later,
                                )
                                right_at = p.subst(right_at, shift)
                                offset_bounds = p.and_intro(
                                    offset_nonnegative, offset_below,
                                )
                                pair = p.apply(
                                    cross, position, left_bounds, offset, offset_bounds,
                                )
                                inner.finish(p.linear(p.goal, using=[pair, left_at, right_at]))
                        cases.finish(inner.result)
                    with cases.right() as not_before:
                        # position >= length(prefix), so later > length(prefix) too.
                        position_at_least = p.order(
                            "not_lt_le", position, length(prefix), using=[not_before],
                        )
                        position_offset = position - length(prefix)
                        later_offset = later - length(prefix)
                        position_nonneg = p.linear(
                            Lit(0) <= position_offset, using=[position_at_least],
                        )
                        later_nonneg = p.linear(
                            Lit(0) <= later_offset, using=[position_at_least, ordered_pair],
                        )
                        position_below = p.linear(
                            position_offset < length(suffix), using=[ordered_pair, later_bound],
                        )
                        later_below = p.linear(
                            later_offset < length(suffix), using=[later_bound],
                        )
                        offset_order = p.linear(
                            position_offset < later_offset, using=[ordered_pair],
                        )
                        left_at = p.order(
                            "seq_concat_right_at", prefix, suffix, position_offset,
                            using=[p.and_intro(position_nonneg, position_below)],
                        )
                        right_at = p.order(
                            "seq_concat_right_at", prefix, suffix, later_offset,
                            using=[p.and_intro(later_nonneg, later_below)],
                        )
                        left_shift = _linear_equality(
                            p, length(prefix) + position_offset == position,
                        )
                        right_shift = _linear_equality(
                            p, length(prefix) + later_offset == later,
                        )
                        left_at = p.subst(left_at, left_shift)
                        right_at = p.subst(right_at, right_shift)
                        pair_bounds = p.and_intro(
                            p.and_intro(position_nonneg, offset_order), later_below,
                        )
                        pair = p.apply(suffix_order, position_offset, later_offset, pair_bounds)
                        cases.finish(p.linear(p.goal, using=[pair, left_at, right_at]))
                fixed_q.finish(cases.result)
            fixed_p.finish(fixed_q.result)
        return fixed_p.result

    return concat_ordered


def _slice_order():
    """A slice of an ordered sequence is ordered."""

    @logos.theorem
    def slice_ordered(xs: Seq, lo: Int, hi: Int):
        window = _slice(xs, lo, hi)
        return logos.chain(
            ordered(length(xs), xs),
            Lit(0) <= lo,
            lo <= hi,
            hi <= length(xs),
            ordered(length(window), window),
        )

    @slice_ordered.proof
    def prove_slice(p, xs, lo, hi):
        ordered_xs = p.assume(ordered(length(xs), xs))
        zero_lo = p.assume(Lit(0) <= lo)
        lo_hi = p.assume(lo <= hi)
        hi_length = p.assume(hi <= length(xs))
        window = _slice(xs, lo, hi)
        bounds = p.and_intro(p.and_intro(zero_lo, lo_hi), hi_length)
        window_length = p.order("seq_slice_len", xs, lo, hi, using=[bounds])
        with p.fix("p") as fixed_p:
            position = fixed_p.variable
            with p.fix("q") as fixed_q:
                later = fixed_q.variable
                inside = p.assume(
                    (Lit(0) <= position) & (position < later)
                    & (later < length(window))
                )
                position_nonnegative = inside.left().left()
                ordered_pair = inside.left().right()
                later_in_window = p.linear(later < hi - lo, using=[inside.right(), window_length])
                position_in_window = p.linear(
                    position < hi - lo, using=[ordered_pair, later_in_window],
                )
                position_at = p.order(
                    "seq_slice_at", xs, lo, hi, position,
                    using=[bounds, p.and_intro(position_nonnegative, position_in_window)],
                )
                later_nonnegative = p.linear(Lit(0) <= later, using=[position_nonnegative, ordered_pair])
                later_at = p.order(
                    "seq_slice_at", xs, lo, hi, later,
                    using=[bounds, p.and_intro(later_nonnegative, later_in_window)],
                )
                shifted_low = p.linear(Lit(0) <= lo + position, using=[zero_lo, position_nonnegative])
                shifted_pair = p.linear(
                    lo + position < lo + later, using=[ordered_pair],
                )
                shifted_high = p.linear(lo + later < length(xs), using=[later_in_window, lo_hi, hi_length])
                ordered_bounds = p.and_intro(
                    p.and_intro(shifted_low, shifted_pair), shifted_high,
                )
                pair = p.apply(ordered_xs, lo + position, lo + later, ordered_bounds)
                fixed_q.finish(p.linear(p.goal, using=[pair, position_at, later_at]))
            fixed_p.finish(fixed_q.result)
        return fixed_p.result

    return slice_ordered


def _short_order():
    """A sequence shorter than two elements is vacuously ordered."""

    @logos.theorem
    def ordered_short(xs: Seq):
        return logos.chain(length(xs) < Lit(2), ordered(length(xs), xs))

    @ordered_short.proof
    def prove_short(p, xs):
        short = p.assume(length(xs) < Lit(2))
        with p.fix("p") as fixed_p:
            position = fixed_p.variable
            with p.fix("q") as fixed_q:
                later = fixed_q.variable
                inside = p.assume(
                    (Lit(0) <= position) & (position < later)
                    & (later < length(xs))
                )
                position_nonnegative = inside.left().left()
                ordered_pair = inside.left().right()
                successor_of_position = p.order(
                    "lt_succ_le", position, later, using=[ordered_pair],
                )
                successor_of_later = p.order(
                    "lt_succ_le", later, length(xs), using=[inside.right()],
                )
                impossible = p.linear(
                    False, using=[position_nonnegative, successor_of_position,
                                  successor_of_later, short],
                )
                fixed_q.finish(p.ex_falso(impossible))
            fixed_p.finish(fixed_q.result)
        return fixed_p.result

    return ordered_short


def _concat_order_at(concat_ordered):
    """The concatenation fact with the length left in its concrete form."""

    @logos.theorem
    def concat_ordered_at(prefix: Seq, suffix: Seq):
        joined = _concat(prefix, suffix)
        return logos.chain(
            ordered(length(prefix), prefix),
            ordered(length(suffix), suffix),
            _cross_bound(prefix, suffix),
            ordered(length(joined), joined),
        )

    @concat_ordered_at.proof
    def prove_concat_at(p, prefix, suffix):
        prefix_order = p.assume(ordered(length(prefix), prefix))
        suffix_order = p.assume(ordered(length(suffix), suffix))
        cross = p.assume(_cross_bound(prefix, suffix))
        applied = p.apply(concat_ordered, prefix, suffix, prefix_order, suffix_order, cross)
        joined_length = p.order("seq_concat_len", prefix, suffix)
        return p.subst(applied, p.symm(joined_length))

    return concat_ordered_at


def _append_order_at(append_ordered):
    """The append fact with the length left in its concrete form."""

    @logos.theorem
    def append_ordered_at(prefix: Seq, x: Int):
        joined = _concat(prefix, _singleton(x))
        return logos.chain(
            ordered(length(prefix), prefix),
            _prefix_bound(prefix, x),
            ordered(length(joined), joined),
        )

    @append_ordered_at.proof
    def prove_append_at(p, prefix, x):
        prefix_order = p.assume(ordered(length(prefix), prefix))
        below = p.assume(_prefix_bound(prefix, x))
        applied = p.apply(append_ordered, prefix, x, prefix_order, below)
        joined = _concat(prefix, _singleton(x))
        joined_length = p.order("seq_concat_len", prefix, _singleton(x))
        one_length = p.order("seq_singleton_len", x)
        concrete = p.subst(joined_length, one_length)
        return p.subst(applied, p.symm(concrete))

    return append_ordered_at


def _build_order():
    append_ordered = _append_order()
    concat_ordered = _concat_order()
    return (
        append_ordered,
        concat_ordered,
        _slice_order(),
        _short_order(),
        _concat_order_at(concat_ordered),
        _append_order_at(append_ordered),
    )


_ORDER_CACHE: tuple | None = None


def _merge_order():
    """The checked order lemmas, built once per process."""
    global _ORDER_CACHE
    if _ORDER_CACHE is None:
        _ORDER_CACHE = _build_order()
    return _ORDER_CACHE


def _order_named(name):
    for theorem in _merge_order():
        if theorem.name == name:
            return theorem
    raise KeyError(name)
