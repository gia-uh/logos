"""Count qualifying values on either side of a proved comparison cut."""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._prefix_fold import _constant_interval, _interval_lemma, _linear_equality
from logos.expr import ForallNode, Lit, Var
from logos.sequence import length, nth


_WIDTH = 2_000_000_000


def _cut_rank(*, factor, from_left):
    """Derive the count on a suffix (ordinary) or prefix (factor-two scan)."""
    def weight(value, threshold):
        difference = value - factor * threshold if from_left else threshold - factor * value
        return (difference + _WIDTH - 1) // _WIDTH

    before, after = (0, 1) if from_left else (1, 0)
    rank, prefix = _constant_interval(weight, name="cross_rank", increment=before)
    suffix = _interval_lemma(rank, weight, after)

    def contributions(xs, threshold, start, stop, expected):
        index = Var("position", int)
        return ForallNode(index, ((start <= index) & (index < stop)) >> (weight(nth(xs, index), threshold) == expected))

    @logos.theorem
    def cut_rank(xs: Seq, threshold: Int, cut: Int):
        answer = length(xs) - cut if from_left else cut
        return logos.chain(
            ~(cut < 0),
            ~(length(xs) < cut),
            contributions(xs, threshold, Lit(0), cut, before),
            contributions(xs, threshold, cut, length(xs), after),
            rank(length(xs), xs, threshold) == answer,
        )

    @cut_rank.proof
    def prove_cut(p, xs, threshold, cut):
        nonnegative = p.assume(~(cut < 0))
        in_sequence = p.assume(~(length(xs) < cut))
        first_weights = p.assume(contributions(xs, threshold, Lit(0), cut, before))
        last_weights = p.assume(contributions(xs, threshold, cut, length(xs), after))
        zero = p.order("le_refl", 0)
        prefix_count = p.apply(prefix, xs, threshold, Lit(0), cut, zero, nonnegative, first_weights)
        cut_nonnegative = p.order("not_lt_le", cut, 0, using=[nonnegative])
        suffix_count = p.apply(suffix, xs, threshold, cut, length(xs), cut_nonnegative, in_sequence, last_weights)
        empty_count = p.recursor_base(rank, xs, threshold)
        return _linear_equality(p, p.goal, prefix_count, suffix_count, empty_count)

    return rank, cut_rank
