"""Prove comparison cuts using sortedness and strict integer boundaries."""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._cross_rank import _WIDTH, _cut_rank
from logos._pair_contract import _PRICE_LIMIT, _values_in_domain
from logos.authoring import Fact, _Scope
from logos.expr import ForallNode, Lit, Var
from logos.sequence import length, nth, sorted


def _sorted_cut(*, factor, from_left):
    rank, count_at_cut = _cut_rank(factor=factor, from_left=from_left)
    before, after = (0, 1) if from_left else (1, 0)

    def difference(value, threshold):
        return value - factor * threshold if from_left else threshold - factor * value

    def boundary(xs, threshold, cut, side):
        edge = nth(xs, cut - 1 if side == "before" else cut)
        strict = (before if side == "before" else after) == 1
        diff = difference(edge, threshold)
        condition = (0 < cut) if side == "before" else (cut < length(xs))
        return condition >> (0 < diff if strict else diff <= 0)

    def weights(xs, threshold, start, stop, bit):
        index = Var("position", int)
        signal = (difference(nth(xs, index), threshold) + _WIDTH - 1) // _WIDTH
        return ForallNode(index, ((start <= index) & (index < stop)) >> (signal == bit))

    @logos.theorem
    def sorted_cut(xs: Seq, threshold: Int, cut: Int):
        answer = length(xs) - cut if from_left else cut
        return logos.chain(
            sorted(xs), _values_in_domain(xs), (1 <= threshold) & (threshold <= _PRICE_LIMIT),
            ~(cut < 0), ~(length(xs) < cut),
            boundary(xs, threshold, cut, "before"), boundary(xs, threshold, cut, "after"),
            rank(length(xs), xs, threshold) == answer,
        )

    @sorted_cut.proof
    def prove_sorted_cut(p, xs, threshold, cut):
        ordered = p.assume(sorted(xs))
        valid_values = p.assume(_values_in_domain(xs))
        valid_threshold = p.assume((1 <= threshold) & (threshold <= _PRICE_LIMIT))
        nonnegative = p.assume(~(cut < 0))
        at_most_length = p.assume(~(length(xs) < cut))
        low = p.assume(boundary(xs, threshold, cut, "before"))
        high = p.assume(boundary(xs, threshold, cut, "after"))
        zero_to_cut = p.order("not_lt_le", cut, 0, using=[nonnegative])
        cut_to_end = p.order("not_lt_le", length(xs), cut, using=[at_most_length])

        def prove_weights(start, stop, bit, edge_condition, *, prefix):
            goal = weights(xs, threshold, start, stop, bit)
            scope = _Scope(p, goal)
            scope._open()
            try:
                with p.fix("position") as fixed:
                    position = fixed.variable
                    inside = p.assume((start <= position) & (position < stop))
                    lower_index = p.linear(0 <= position, using=[inside.left(), zero_to_cut])
                    upper_index = p.linear(position < length(xs), using=[inside.right(), cut_to_end])
                    if prefix:
                        edge = cut - 1
                        before_cut = p.order("lt_succ_le", position, cut, using=[inside.right()])
                        through_edge = p.linear(position <= edge, using=[before_cut])
                        edge_bound = p.linear(edge < length(xs), using=[cut_to_end])
                        values_order = p.order("sorted_elim", xs, position, edge,
                                               using=[ordered, lower_index, through_edge, edge_bound])
                        edge_guard = p.linear(0 < cut, using=[inside.right(), lower_index])
                    else:
                        edge = cut
                        values_order = p.order("sorted_elim", xs, edge, position,
                                               using=[ordered, zero_to_cut, inside.left(), upper_index])
                        edge_guard = p.linear(cut < length(xs), using=[inside.left(), upper_index])
                    edge_fact = p.apply(edge_condition, edge_guard)
                    prices = p.apply(valid_values, position, p.and_intro(lower_index, upper_index))
                    delta = difference(nth(xs, position), threshold)
                    numerator = delta + _WIDTH - 1
                    if bit == 1:
                        positive = p.linear(0 < delta, using=[values_order, edge_fact])
                        integer_lower = p.order("lt_succ_le", 0, delta, using=[positive])
                    else:
                        integer_lower = p.linear(1 - _WIDTH <= delta,
                                                 using=[prices.left(), prices.right(), valid_threshold.left(), valid_threshold.right()])
                    denominator = Lit(_WIDTH)
                    lower = p.linear(Lit(bit) * denominator <= numerator, using=[integer_lower])
                    if bit == 1:
                        upper = p.linear(numerator < (Lit(bit) + 1) * denominator,
                                         using=[prices.left(), prices.right(), valid_threshold.left(), valid_threshold.right()])
                    else:
                        nonpositive = p.linear(delta <= 0, using=[values_order, edge_fact])
                        upper = p.linear(numerator < (Lit(bit) + 1) * denominator, using=[nonpositive])
                    positive_denominator = p.linear(0 < denominator)
                    fixed.finish(p.order("div_floor_interval", numerator, denominator, bit,
                                         using=[positive_denominator, lower, upper]))
                scope.finish(fixed.result)
            finally:
                scope.close()
            return Fact(p, goal, scope.proof)

        first = prove_weights(Lit(0), cut, before, low, prefix=True)
        second = prove_weights(cut, length(xs), after, high, prefix=False)
        return p.apply(count_at_cut, xs, threshold, cut, nonnegative, at_most_length, first, second)

    return rank, sorted_cut
