"""Checked step lemmas for the emitted-prefix merge invariant.

Each lemma is a statement about two sequences and two integer cursors, with
every premise written out.  The program VC search cites them by their checked
statement, so the source loop never has to re-derive an index split inline.
"""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._merge_contract import lower_start, ordered, prefix_start
from logos._merge_order import _cross_bound
from logos._prefix_fold import _linear_equality
from logos.expr import ForallNode, Lit, Not, Var
from logos.sequence import _concat, _singleton, _slice, length, nth

_P = Var("prefix_p", int)


def _head_bound(prefix, xs, start):
    return ForallNode(
        _P,
        ((Lit(0) <= _P) & (_P < length(prefix))) >> (nth(prefix, _P) <= nth(xs, start)),
    )


def _joined_length(p, prefix, suffix):
    return p.order("seq_concat_len", prefix, suffix)


def _singleton_at(p, value, offset):
    """``singleton(value)[offset] = value`` for a proved zero offset."""
    singleton_at = p.order("seq_singleton_at", value)
    return singleton_at, offset


def _append_prefix_after():
    """Advance the emitted-prefix bound past one element of the same input."""

    @logos.theorem
    def append_prefix_after(prefix: Seq, xs: Seq, start: Int):
        joined = _concat(prefix, _singleton(nth(xs, start)))
        return logos.chain(
            Lit(0) <= start,
            start < length(xs),
            ordered(length(xs), xs),
            _head_bound(prefix, xs, start),
            prefix_start(prefix, xs, start),
            prefix_start(joined, xs, start + Lit(1)),
        )

    @append_prefix_after.proof
    def prove_after(p, prefix, xs, start):
        start_nonnegative = p.assume(Lit(0) <= start)
        start_in_xs = p.assume(start < length(xs))
        xs_order = p.assume(ordered(length(xs), xs))
        head = p.assume(_head_bound(prefix, xs, start))
        old = p.assume(prefix_start(prefix, xs, start))
        joined = _concat(prefix, _singleton(nth(xs, start)))
        joined_length = _joined_length(p, prefix, _singleton(nth(xs, start)))
        one_length = p.order("seq_singleton_len", nth(xs, start))
        concrete_length = p.subst(joined_length, one_length)
        with p.fix("position") as fixed_p:
            position = fixed_p.variable
            outer = p.assume((Lit(0) <= position) & (position < length(joined)))
            with p.fix("later") as fixed_q:
                later = fixed_q.variable
                inner = p.assume(((start + Lit(1)) <= later) & (later < length(xs)))
                position_nonnegative = outer.left()
                position_in_joined = outer.right()
                later_at_least = inner.left()
                later_in_xs = inner.right()
                start_at_most_later = p.linear(start <= later, using=[later_at_least])
                later_nonnegative = p.linear(Lit(0) <= later, using=[start_nonnegative, start_at_most_later])
                with p.cases(p.order("lt_decidable", position, length(prefix))) as cases:
                    with cases.left() as before:
                        position_in_prefix = p.linear(position < length(prefix), using=[before])
                        old_bounds = p.and_intro(position_nonnegative, position_in_prefix)
                        old_read = p.order(
                            "seq_concat_left_at", prefix, _singleton(nth(xs, start)), position,
                            using=[old_bounds],
                        )
                        extended = p.apply(
                            old, position, old_bounds,
                            later, p.and_intro(start_at_most_later, later_in_xs),
                        )
                        cases.finish(p.linear(p.goal, using=[extended, old_read]))
                    with cases.right() as not_before:
                        at_least = p.order("not_lt_le", position, length(prefix), using=[not_before])
                        below_one = p.linear(
                            position < length(prefix) + Lit(1),
                            using=[position_in_joined, concrete_length],
                        )
                        at_most = p.order("lt_add_one_le", position, length(prefix), using=[below_one])
                        same = p.order("le_antisymm", position, length(prefix), using=[at_least, at_most])
                        offset = position - length(prefix)
                        zero = _linear_equality(p, offset == Lit(0), same)
                        zero_nonnegative = p.linear(Lit(0) <= offset, using=[same])
                        zero_below_one = p.linear(offset < Lit(1), using=[same])
                        singleton_length = p.order("seq_singleton_len", nth(xs, start))
                        below_singleton = p.subst(zero_below_one, p.symm(singleton_length))
                        right_read = p.order(
                            "seq_concat_right_at", prefix, _singleton(nth(xs, start)), offset,
                            using=[p.and_intro(zero_nonnegative, below_singleton)],
                        )
                        shift = _linear_equality(p, length(prefix) + offset == position)
                        right_read = p.subst(right_read, shift)
                        singleton_at, _ = _singleton_at(p, nth(xs, start), offset)
                        singleton_at = p.subst(singleton_at, p.symm(zero))
                        right_value = p.trans(right_read, singleton_at)
                        start_below_later = p.linear(start < later, using=[start_nonnegative, later_at_least])
                        ordered_bounds = p.and_intro(
                            p.and_intro(start_nonnegative, start_below_later), later_in_xs,
                        )
                        pair = p.apply(xs_order, start, later, ordered_bounds)
                        cases.finish(p.linear(p.goal, using=[pair, right_value]))
                fixed_q.finish(cases.result)
            fixed_p.finish(fixed_q.result)
        return fixed_p.result

    return append_prefix_after


def _append_prefix_keep():
    """Keep the emitted-prefix bound into a different input sequence."""

    @logos.theorem
    def append_prefix_keep(prefix: Seq, xs: Seq, start: Int, x: Int):
        joined = _concat(prefix, _singleton(x))
        return logos.chain(
            Lit(0) <= start,
            start < length(xs),
            ordered(length(xs), xs),
            x <= nth(xs, start),
            prefix_start(prefix, xs, start),
            prefix_start(joined, xs, start),
        )

    @append_prefix_keep.proof
    def prove_keep(p, prefix, xs, start, x):
        start_nonnegative = p.assume(Lit(0) <= start)
        start_in_xs = p.assume(start < length(xs))
        xs_order = p.assume(ordered(length(xs), xs))
        below_head = p.assume(x <= nth(xs, start))
        old = p.assume(prefix_start(prefix, xs, start))
        joined = _concat(prefix, _singleton(x))
        joined_length = _joined_length(p, prefix, _singleton(x))
        one_length = p.order("seq_singleton_len", x)
        concrete_length = p.subst(joined_length, one_length)
        with p.fix("position") as fixed_p:
            position = fixed_p.variable
            outer = p.assume((Lit(0) <= position) & (position < length(joined)))
            with p.fix("later") as fixed_q:
                later = fixed_q.variable
                inner = p.assume((start <= later) & (later < length(xs)))
                position_nonnegative = outer.left()
                position_in_joined = outer.right()
                later_at_least = inner.left()
                later_in_xs = inner.right()
                with p.cases(p.order("lt_decidable", position, length(prefix))) as cases:
                    with cases.left() as before:
                        position_in_prefix = p.linear(position < length(prefix), using=[before])
                        old_bounds = p.and_intro(position_nonnegative, position_in_prefix)
                        old_read = p.order(
                            "seq_concat_left_at", prefix, _singleton(x), position,
                            using=[old_bounds],
                        )
                        extended = p.apply(
                            old, position, old_bounds,
                            later, p.and_intro(later_at_least, later_in_xs),
                        )
                        cases.finish(p.linear(p.goal, using=[extended, old_read]))
                    with cases.right() as not_before:
                        at_least = p.order("not_lt_le", position, length(prefix), using=[not_before])
                        below_one = p.linear(
                            position < length(prefix) + Lit(1),
                            using=[position_in_joined, concrete_length],
                        )
                        at_most = p.order("lt_add_one_le", position, length(prefix), using=[below_one])
                        same = p.order("le_antisymm", position, length(prefix), using=[at_least, at_most])
                        offset = position - length(prefix)
                        zero = _linear_equality(p, offset == Lit(0), same)
                        zero_nonnegative = p.linear(Lit(0) <= offset, using=[same])
                        zero_below_one = p.linear(offset < Lit(1), using=[same])
                        singleton_length = p.order("seq_singleton_len", x)
                        below_singleton = p.subst(zero_below_one, p.symm(singleton_length))
                        right_read = p.order(
                            "seq_concat_right_at", prefix, _singleton(x), offset,
                            using=[p.and_intro(zero_nonnegative, below_singleton)],
                        )
                        shift = _linear_equality(p, length(prefix) + offset == position)
                        right_read = p.subst(right_read, shift)
                        singleton_at, _ = _singleton_at(p, x, offset)
                        singleton_at = p.subst(singleton_at, p.symm(zero))
                        right_value = p.trans(right_read, singleton_at)
                        with p.cases(p.order("lt_decidable", start, later)) as order_cases:
                            with order_cases.left() as start_before:
                                ordered_bounds = p.and_intro(
                                    p.and_intro(start_nonnegative, p.linear(start < later, using=[start_before])),
                                    later_in_xs,
                                )
                                pair = p.apply(xs_order, start, later, ordered_bounds)
                                order_cases.finish(p.linear(p.goal, using=[pair, below_head, right_value]))
                            with order_cases.right() as not_start_before:
                                later_at_most = p.order("not_lt_le", start, later, using=[not_start_before])
                                same_start = p.order("le_antisymm", later, start, using=[later_at_most, later_at_least])
                                reflexive = p.order("le_refl", nth(xs, later))
                                rewritten = p.subst(reflexive, same_start)
                                order_cases.finish(p.linear(p.goal, using=[rewritten, below_head, right_value]))
                        cases.finish(order_cases.result)
                fixed_q.finish(cases.result)
            fixed_p.finish(fixed_q.result)
        return fixed_p.result

    return append_prefix_keep


def _advance_lower():
    """Take one more left element into the decided-comparisons bound."""

    @logos.theorem
    def advance_lower(left: Seq, right: Seq, i: Int, j: Int):
        return logos.chain(
            lower_start(left, right, i, j),
            nth(left, i) <= nth(right, j),
            lower_start(left, right, i + Lit(1), j),
        )

    @advance_lower.proof
    def prove_advance(p, left, right, i, j):
        old = p.assume(lower_start(left, right, i, j))
        head = p.assume(nth(left, i) <= nth(right, j))
        guard = p.assume(j < length(right))
        previous_bound = p.apply(old, guard)
        with p.fix("position") as fixed_p:
            position = fixed_p.variable
            bounds = p.assume((Lit(0) <= position) & (position < i + Lit(1)))
            position_nonnegative = bounds.left()
            position_below = bounds.right()
            with p.cases(p.order("lt_decidable", position, i)) as cases:
                with cases.left() as before:
                    in_old = p.linear(position < i, using=[before])
                    cases.finish(p.apply(
                        previous_bound, position, p.and_intro(position_nonnegative, in_old),
                    ))
                with cases.right() as not_before:
                    at_least = p.order("not_lt_le", position, i, using=[not_before])
                    at_most = p.order("lt_add_one_le", position, i, using=[position_below])
                    same = p.order("le_antisymm", position, i, using=[at_least, at_most])
                    cases.finish(p.subst(head, p.symm(same)))
            fixed_p.finish(cases.result)
        return fixed_p.result

    return advance_lower


def _advance_lower_right():
    """Move the right head forward one position."""

    @logos.theorem
    def advance_lower_right(left: Seq, right: Seq, i: Int, j: Int):
        return logos.chain(
            Lit(0) <= j,
            j + Lit(1) < length(right),
            ordered(length(right), right),
            lower_start(left, right, i, j),
            lower_start(left, right, i, j + Lit(1)),
        )

    @advance_lower_right.proof
    def prove_advance_right(p, left, right, i, j):
        j_nonnegative = p.assume(Lit(0) <= j)
        successor_in_right = p.assume(j + Lit(1) < length(right))
        right_order = p.assume(ordered(length(right), right))
        old = p.assume(lower_start(left, right, i, j))
        current_in_right = p.linear(j < length(right), using=[successor_in_right])
        previous_bound = p.apply(old, current_in_right)
        successor = p.linear(j < j + Lit(1))
        ordered_bounds = p.and_intro(p.and_intro(j_nonnegative, successor), successor_in_right)
        ordered_pair = p.apply(right_order, j, j + Lit(1), ordered_bounds)
        p.assume(j + Lit(1) < length(right))
        with p.fix("position") as fixed_p:
            position = fixed_p.variable
            bounds = p.assume((Lit(0) <= position) & (position < i))
            position_nonnegative = bounds.left()
            position_below = bounds.right()
            previous = p.apply(previous_bound, position, p.and_intro(position_nonnegative, position_below))
            fixed_p.finish(p.order(
                "le_trans", nth(left, position), nth(right, j), nth(right, j + Lit(1)),
                using=[previous, ordered_pair],
            ))
        return fixed_p.result

    return advance_lower_right


def _closed_fact(p, goal, body):
    """Prove a standalone quantified fact in its own scope."""
    from logos.authoring import Fact, _Scope

    scope = _Scope(p, goal)
    scope._open()
    try:
        scope.finish(body())
    finally:
        scope.close()
    return Fact(p, goal, scope.proof)


def _finish_ordered(concat_ordered_at, slice_ordered):
    """Order the emitted prefix once the loop has stopped.

    At exit at least one input has been exhausted, so the mixed block that
    would need a left-to-right comparison is empty.  The two cross bounds are
    the emitted-prefix bounds; every index split is on the old prefix boundary.
    """

    @logos.theorem
    def finish_ordered(merged: Seq, left: Seq, right: Seq, i: Int, j: Int):
        left_tail = _slice(left, i, length(left))
        right_tail = _slice(right, j, length(right))
        joined = _concat(_concat(merged, left_tail), right_tail)
        return logos.chain(
            Lit(0) <= i, i <= length(left),
            Lit(0) <= j, j <= length(right),
            length(merged) == i + j,
            ordered(length(merged), merged),
            ordered(length(left), left),
            ordered(length(right), right),
            prefix_start(merged, left, i),
            prefix_start(merged, right, j),
            Not((i < length(left)) & (j < length(right))),
            ordered(length(joined), joined),
        )

    @finish_ordered.proof
    def prove_finish(p, merged, left, right, i, j):
        i_nonnegative = p.assume(Lit(0) <= i)
        i_in_left = p.assume(i <= length(left))
        j_nonnegative = p.assume(Lit(0) <= j)
        j_in_right = p.assume(j <= length(right))
        p.assume(length(merged) == i + j)
        merged_order = p.assume(ordered(length(merged), merged))
        left_order = p.assume(ordered(length(left), left))
        right_order = p.assume(ordered(length(right), right))
        below_left = p.assume(prefix_start(merged, left, i))
        below_right = p.assume(prefix_start(merged, right, j))
        stopped = p.assume(~((i < length(left)) & (j < length(right))))
        left_tail = _slice(left, i, length(left))
        right_tail = _slice(right, j, length(right))
        first = _concat(merged, left_tail)

        i_at_most = p.order("le_refl", length(left))
        j_at_most = p.order("le_refl", length(right))
        left_bounds = p.and_intro(p.and_intro(i_nonnegative, i_in_left), i_at_most)
        right_bounds = p.and_intro(p.and_intro(j_nonnegative, j_in_right), j_at_most)
        left_tail_length = p.order("seq_slice_len", left, i, length(left), using=[left_bounds])
        right_tail_length = p.order("seq_slice_len", right, j, length(right), using=[right_bounds])
        left_tail_order = p.apply(slice_ordered, left, i, length(left),
                                  left_order, i_nonnegative, i_in_left, i_at_most)
        right_tail_order = p.apply(slice_ordered, right, j, length(right),
                                   right_order, j_nonnegative, j_in_right, j_at_most)
        first_length = p.order("seq_concat_len", merged, left_tail)

        def prove_left_cross():
            with p.fix("position") as fixed_p:
                position = fixed_p.variable
                outer = p.assume((Lit(0) <= position) & (position < length(merged)))
                with p.fix("later") as fixed_q:
                    later = fixed_q.variable
                    inner = p.assume((Lit(0) <= later) & (later < length(left_tail)))
                    later_in_window = p.linear(
                        later < length(left) - i, using=[inner.right(), left_tail_length],
                    )
                    later_read = p.order(
                        "seq_slice_at", left, i, length(left), later,
                        using=[left_bounds, p.and_intro(inner.left(), later_in_window)],
                    )
                    shifted_later = p.linear(i + later < length(left), using=[later_in_window, i_in_left])
                    below = p.apply(
                        below_left, position, outer,
                        i + later, p.and_intro(p.linear(i <= i + later, using=[inner.left()]), shifted_later),
                    )
                    fixed_q.finish(p.linear(p.goal, using=[below, later_read]))
                fixed_p.finish(fixed_q.result)
            return fixed_p.result

        left_cross = _closed_fact(p, _cross_bound(merged, left_tail), prove_left_cross)
        first_order = p.apply(concat_ordered_at, merged, left_tail,
                              merged_order, left_tail_order, left_cross)

        def prove_right_cross():
            with p.fix("position") as fixed_p:
                position = fixed_p.variable
                outer = p.assume((Lit(0) <= position) & (position < length(first)))
                with p.fix("later") as fixed_q:
                    later = fixed_q.variable
                    inner = p.assume((Lit(0) <= later) & (later < length(right_tail)))
                    later_in_window = p.linear(
                        later < length(right) - j, using=[inner.right(), right_tail_length],
                    )
                    later_read = p.order(
                        "seq_slice_at", right, j, length(right), later,
                        using=[right_bounds, p.and_intro(inner.left(), later_in_window)],
                    )
                    shifted_later = p.linear(j + later < length(right), using=[later_in_window, j_in_right])
                    with p.cases(p.order("lt_decidable", position, length(merged))) as prefix_cases:
                        with prefix_cases.left() as in_prefix:
                            position_in_prefix = p.linear(position < length(merged), using=[in_prefix])
                            prefix_read = p.order(
                                "seq_concat_left_at", merged, left_tail, position,
                                using=[p.and_intro(outer.left(), position_in_prefix)],
                            )
                            below = p.apply(
                                below_right, position,
                                p.and_intro(outer.left(), position_in_prefix),
                                j + later, p.and_intro(p.linear(j <= j + later, using=[inner.left()]), shifted_later),
                            )
                            prefix_cases.finish(p.linear(p.goal, using=[below, prefix_read, later_read]))
                        with prefix_cases.right() as not_in_prefix:
                            position_at_least = p.order("not_lt_le", position, length(merged), using=[not_in_prefix])
                            offset = position - length(merged)
                            offset_nonnegative = p.linear(Lit(0) <= offset, using=[position_at_least])
                            offset_below = p.linear(offset < length(left_tail), using=[outer.right(), first_length])
                            tail_nonempty = p.linear(Lit(0) < length(left_tail), using=[offset_nonnegative, offset_below])
                            with p.cases(p.order("lt_decidable", i, length(left))) as exit_cases:
                                with exit_cases.left() as inside_left:
                                    with p.cases(p.order("lt_decidable", j, length(right))) as right_cases:
                                        with right_cases.left() as inside_right:
                                            clash = p.not_elim(stopped, p.and_intro(inside_left, inside_right))
                                            right_cases.finish(p.ex_falso(clash))
                                        with right_cases.right() as outside_right:
                                            right_at_most = p.order("not_lt_le", j, length(right), using=[outside_right])
                                            same_j = p.order("le_antisymm", j, length(right), using=[right_at_most, j_in_right])
                                            empty_tail = _linear_equality(
                                                p, length(right_tail) == Lit(0),
                                                right_tail_length, same_j,
                                            )
                                            impossible = p.linear(False, using=[inner.left(), inner.right(), empty_tail])
                                            right_cases.finish(p.ex_falso(impossible))
                                    exit_cases.finish(right_cases.result)
                                with exit_cases.right() as outside_left:
                                    exhausted = p.order("not_lt_le", i, length(left), using=[outside_left])
                                    same_i = p.order("le_antisymm", i, length(left), using=[exhausted, i_in_left])
                                    empty_tail = _linear_equality(p, length(left_tail) == Lit(0), left_tail_length, same_i)
                                    impossible = p.linear(False, using=[tail_nonempty, empty_tail])
                                    exit_cases.finish(p.ex_falso(impossible))
                            prefix_cases.finish(exit_cases.result)
                    fixed_q.finish(prefix_cases.result)
                fixed_p.finish(fixed_q.result)
            return fixed_p.result

        right_cross = _closed_fact(p, _cross_bound(first, right_tail), prove_right_cross)
        return p.apply(concat_ordered_at, first, right_tail,
                       first_order, right_tail_order, right_cross)

    return finish_ordered


_MERGE_CACHE = None


def _le_of_not_le():
    """Total order: a failed ``y <= x`` gives ``x <= y``."""

    @logos.theorem
    def le_of_not_le(x: Int, y: Int):
        return logos.chain(~(y <= x), x <= y)

    @le_of_not_le.proof
    def prove_le(p, x, y):
        negated = p.assume(~(y <= x))
        with p.cases(p.order("lt_trichotomy", x, y)) as cases:
            with cases.left() as less:
                cases.finish(p.order("lt_to_le", x, y, using=[less]))
            with cases.right() as rest:
                with p.cases(rest) as alternatives:
                    with alternatives.left() as same:
                        reflexive = p.order("le_refl", y)
                        alternatives.finish(p.subst(reflexive, p.symm(same)))
                    with alternatives.right() as greater:
                        ordered = p.order("lt_to_le", y, x, using=[greater])
                        alternatives.finish(p.ex_falso(p.not_elim(negated, ordered)))
                cases.finish(alternatives.result)
        return cases.result

    return le_of_not_le


def _merge_lemmas():
    """The checked step and exit lemmas, built once per process."""
    global _MERGE_CACHE
    if _MERGE_CACHE is None:
        from logos._merge_order import _order_named

        _MERGE_CACHE = (
            _append_prefix_after(),
            _append_prefix_keep(),
            _advance_lower(),
            _advance_lower_right(),
            _le_of_not_le(),
            _finish_ordered(_order_named("concat_ordered_at"), _order_named("slice_ordered")),
        )
    return _MERGE_CACHE
