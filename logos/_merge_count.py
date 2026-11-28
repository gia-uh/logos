"""Checked count lemmas for the savings merge loop.

The loop counter adds ``len(left) - i`` when it takes ``right[j]``.  That block
is the number of left elements above ``right[j]``, which is a row of the
two-sequence rectangle.  These lemmas prove the block, the empty tail after the
left input is exhausted, and the exit identity, so the loop's counter can be
tied to the rectangle the transport lemmas already move.
"""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._merge_contract import ordered
from logos._pair_contract import _PRICE_LIMIT, _values_in_domain
from logos._prefix_fold import _constant_interval, _interval_lemma, _linear_equality
from logos._rectangle_transport import _rectangle_folds, _rectangle_laws
from logos.expr import ForallNode, Lit, Not, Var
from logos.sequence import length, nth

_WIDTH = 2_000_000_000
_LIMIT = _PRICE_LIMIT
_POSITION = Var("position", int)


def _weight(value, threshold):
    return (value - threshold + _WIDTH - 1) // _WIDTH


def _proved_forall(p, goal, body):
    """Prove a quantified fact in its own scope and return it as a fact."""
    from logos.authoring import Fact, _Scope

    scope = _Scope(p, goal)
    scope._open()
    try:
        scope.finish(body())
    finally:
        scope.close()
    return Fact(p, goal, scope.proof)


def _not_negative(p, lower, variable):
    with p.negate(~(variable < 0)) as natural:
        natural.finish(p.linear(False, using=[natural.assumption, lower]))
    return natural.result


def _weight_lemmas():
    @logos.theorem
    def weight_zero(x: Int, q: Int):
        return logos.chain(
            1 <= x, x <= _LIMIT, 1 <= q, q <= _LIMIT, x <= q,
            _weight(x, q) == Lit(0),
        )

    @weight_zero.proof
    def prove_zero(p, x, q):
        x_low = p.assume(1 <= x)
        x_high = p.assume(x <= _LIMIT)
        q_low = p.assume(1 <= q)
        q_high = p.assume(q <= _LIMIT)
        below = p.assume(x <= q)
        width = Lit(_WIDTH)
        zero_width = p.linear(Lit(0) < width)
        numerator = x - q + _WIDTH - 1
        lower = p.linear(Lit(0) * width <= numerator, using=[x_low, q_high])
        upper = p.linear(numerator < (Lit(0) + Lit(1)) * width, using=[below])
        return p.order("div_floor_interval", numerator, width, Lit(0),
                       using=[zero_width, lower, upper])

    @logos.theorem
    def weight_one(x: Int, q: Int):
        return logos.chain(
            1 <= x, x <= _LIMIT, 1 <= q, q <= _LIMIT, q < x,
            _weight(x, q) == Lit(1),
        )

    @weight_one.proof
    def prove_one(p, x, q):
        x_low = p.assume(1 <= x)
        x_high = p.assume(x <= _LIMIT)
        q_low = p.assume(1 <= q)
        q_high = p.assume(q <= _LIMIT)
        above = p.assume(q < x)
        width = Lit(_WIDTH)
        zero_width = p.linear(Lit(0) < width)
        numerator = x - q + _WIDTH - 1
        successor = p.order("lt_succ_le", q, x, using=[above])
        lower = p.linear(Lit(1) * width <= numerator, using=[successor])
        upper = p.linear(numerator < (Lit(1) + Lit(1)) * width, using=[x_high, q_low])
        return p.order("div_floor_interval", numerator, width, Lit(1),
                       using=[zero_width, lower, upper])

    return weight_zero, weight_one


def _not_negative(p, lower, variable):
    with p.negate(~(variable < Lit(0))) as natural:
        natural.finish(p.linear(False, using=[natural.assumption, lower]))
    return natural.result


def _not_less(p, upper, lower, lower_at_most):
    """``~(upper < lower)`` from ``lower <= upper``."""
    with p.negate(~(upper < lower)) as strict:
        strict.finish(p.linear(False, using=[strict.assumption, lower_at_most]))
    return strict.result


def _contributions(xs, threshold, start, stop, bit):
    return ForallNode(
        _POSITION,
        ((start <= _POSITION) & (_POSITION < stop))
        >> (_weight(nth(xs, _POSITION), threshold) == Lit(bit)),
    )


def _count_from_cut(weight_zero, weight_one):
    """``rowsum`` of the full left input, cut at the cursor ``i``."""
    _, rank, _, rowsum, _, _, _ = _rectangle_folds()
    _, _, rowsum_agrees_rank, *_ = _rectangle_laws()
    zero_interval = _interval_lemma(rank, _weight, 0)
    one_interval = _interval_lemma(rank, _weight, 1)

    @logos.theorem
    def cross_row_count(left: Seq, right: Seq, i: Int, j: Int):
        ordered_left = ordered(length(left), left)
        earlier = _earlier(left, right, i, j)
        return logos.chain(
            Lit(0) <= i, i <= length(left), i < length(left),
            Lit(0) <= j, j < length(right),
            ordered_left, _values_in_domain(left), _values_in_domain(right),
            earlier, nth(right, j) < nth(left, i),
            rowsum(length(left), left, right, j) == length(left) - i,
        )

    @cross_row_count.proof
    def prove_cut(p, left, right, i, j):
        i_nonnegative = p.assume(Lit(0) <= i)
        i_in_left = p.assume(i <= length(left))
        i_below = p.assume(i < length(left))
        j_nonnegative = p.assume(Lit(0) <= j)
        j_in_right = p.assume(j < length(right))
        left_order = p.assume(ordered(length(left), left))
        left_domain = p.assume(_values_in_domain(left))
        right_domain = p.assume(_values_in_domain(right))
        earlier = p.assume(_earlier(left, right, i, j))
        head_above = p.assume(nth(right, j) < nth(left, i))
        threshold = nth(right, j)
        threshold_bounds = p.apply(right_domain, j, p.and_intro(j_nonnegative, j_in_right))
        threshold_low = threshold_bounds.left()
        threshold_high = threshold_bounds.right()

        def element_bounds(position, lower, upper):
            bounds = p.apply(left_domain, position, p.and_intro(lower, upper))
            return bounds.left(), bounds.right()

        def zero_contributions():
            goal = _contributions(left, threshold, Lit(0), i, 0)
            with p.fix("position") as fixed:
                position = fixed.variable
                inside = p.assume((Lit(0) <= position) & (position < i))
                low, high = element_bounds(
                    position, inside.left(),
                    p.linear(position < length(left), using=[inside.right(), i_in_left]),
                )
                at_most = p.apply(earlier, position, inside)
                fixed.finish(p.apply(
                    weight_zero, nth(left, position), threshold,
                    low, high, threshold_low, threshold_high, at_most,
                ))
            return fixed.result

        def one_contributions():
            goal = _contributions(left, threshold, i, length(left), 1)
            with p.fix("position") as fixed:
                position = fixed.variable
                inside = p.assume((i <= position) & (position < length(left)))
                low, high = element_bounds(
                    position, p.linear(Lit(0) <= position, using=[i_nonnegative, inside.left()]),
                    inside.right(),
                )
                with p.cases(p.order("lt_decidable", i, position)) as cases:
                    with cases.left() as after_head:
                        ordered_pair = p.apply(
                            left_order, i, position,
                            p.and_intro(
                                p.and_intro(i_nonnegative, after_head),
                                p.linear(position < length(left), using=[inside.right()]),
                            ),
                        )
                        above = p.linear(threshold < nth(left, position), using=[head_above, ordered_pair])
                        cases.finish(p.apply(
                            weight_one, nth(left, position), threshold,
                            low, high, threshold_low, threshold_high, above,
                        ))
                    with cases.right() as not_after:
                        position_at_most = p.order("not_lt_le", i, position, using=[not_after])
                        same = p.order("le_antisymm", i, position,
                                       using=[p.linear(i <= position, using=[inside.left()]),
                                              position_at_most])
                        rewritten = p.subst(head_above, same)
                        cases.finish(p.apply(
                            weight_one, nth(left, position), threshold,
                            low, high, threshold_low, threshold_high, rewritten,
                        ))
                fixed.finish(cases.result)
            return fixed.result

        first = _proved_forall(p, _contributions(left, threshold, Lit(0), i, 0), zero_contributions)
        second = _proved_forall(p, _contributions(left, threshold, i, length(left), 1), one_contributions)
        zero = p.order("le_refl", Lit(0))
        head_not_negative = _not_negative(p, i_nonnegative, i)
        length_not_below = _not_less(p, length(left), i, i_in_left)
        prefix_count = p.apply(zero_interval, left, threshold, Lit(0), i, zero, head_not_negative, first)
        suffix_count = p.apply(one_interval, left, threshold, i, length(left),
                               i_nonnegative, length_not_below, second)
        base = p.recursor_base(rank, left, threshold)
        bridge = p.apply(rowsum_agrees_rank, left, right, length(left), j,
                         p.order("length_nonneg", left))
        return _linear_equality(
            p, p.goal, bridge, prefix_count, suffix_count, base,
        )

    return cross_row_count


def _zero_row_left(left, right, j):
    p_position = Var("zero_p", int)
    return ForallNode(
        p_position,
        ((Lit(0) <= p_position) & (p_position < length(left)))
        >> (nth(left, p_position) <= nth(right, j)),
    )


def _exhausted_row(weight_zero):
    """When every left element is at most the right head, the row is zero."""
    _, rank, _, rowsum, _, _, _ = _rectangle_folds()
    _, _, rowsum_agrees_rank, *_ = _rectangle_laws()
    zero_interval = _interval_lemma(rank, _weight, 0)

    @logos.theorem
    def cross_row_zero(left: Seq, right: Seq, j: Int):
        return logos.chain(
            Lit(0) <= j, j < length(right),
            _values_in_domain(left), _values_in_domain(right),
            _zero_row_left(left, right, j),
            rowsum(length(left), left, right, j) == Lit(0),
        )

    @cross_row_zero.proof
    def prove_zero_row(p, left, right, j):
        j_nonnegative = p.assume(Lit(0) <= j)
        j_in_right = p.assume(j < length(right))
        left_domain = p.assume(_values_in_domain(left))
        right_domain = p.assume(_values_in_domain(right))
        exhausted = p.assume(_zero_row_left(left, right, j))
        threshold = nth(right, j)
        threshold_bounds = p.apply(right_domain, j, p.and_intro(j_nonnegative, j_in_right))
        threshold_low = threshold_bounds.left()
        threshold_high = threshold_bounds.right()
        position = Var("zero_p", int)

        def contributions():
            goal = _contributions(left, threshold, Lit(0), length(left), 0)
            with p.fix("position") as fixed:
                fixed_position = fixed.variable
                inside = p.assume((Lit(0) <= fixed_position) & (fixed_position < length(left)))
                element = p.apply(left_domain, fixed_position, inside)
                at_most = p.apply(exhausted, fixed_position, inside)
                fixed.finish(p.apply(
                    weight_zero, nth(left, fixed_position), threshold,
                    element.left(), element.right(), threshold_low, threshold_high, at_most,
                ))
            return fixed.result

        zeros = _proved_forall(p, _contributions(left, threshold, Lit(0), length(left), 0), contributions)
        zero = p.order("le_refl", Lit(0))
        length_nonnegative = p.order("length_nonneg", left)
        length_not_negative = _not_negative(p, length_nonnegative, length(left))
        counted = p.apply(zero_interval, left, threshold, Lit(0), length(left),
                          zero, length_not_negative, zeros)
        base = p.recursor_base(rank, left, threshold)
        bridge = p.apply(rowsum_agrees_rank, left, right, length(left), j, length_nonnegative)
        return _linear_equality(p, p.goal, bridge, counted, base)

    return cross_row_zero


def _earlier(left, right, i, j):
    p_position = Var("ordered_p", int)
    return ForallNode(
        p_position,
        ((Lit(0) <= p_position) & (p_position < i))
        >> (nth(left, p_position) <= nth(right, j)),
    )


def _merge_count_lemmas():
    """The checked count lemmas, built once per process."""
    global _COUNT_CACHE
    if _COUNT_CACHE is None:
        zero, one = _weight_lemmas()
        _COUNT_CACHE = (zero, one, _count_from_cut(zero, one), _exhausted_row(zero))
    return _COUNT_CACHE


_COUNT_CACHE = None
