"""Derive the exact contribution of a slice from the original prefix sums."""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._prefix_fold import _linear_equality
from logos.expr import Lit
from logos.sequence import _slice, _slice_bounds, length


def _slice_lemmas(total):
    @logos.theorem
    def slice_prefix(xs: Seq, lo: Int, hi: Int, count: Int, threshold: Int):
        cut = _slice(xs, lo, hi)
        return logos.chain(
            _slice_bounds(xs, lo, hi), ~(count < 0), count <= hi - lo,
            total(count, cut, threshold) == total(lo + count, xs, threshold) - total(lo, xs, threshold),
        )

    @slice_prefix.proof
    def prove_prefix(p, xs, lo, hi, count, threshold):
        valid_slice = p.assume(_slice_bounds(xs, lo, hi))
        left_nonnegative = valid_slice.left().left()
        nonnegative = p.assume(~(count < 0))
        cut = _slice(xs, lo, hi)
        with p.induction(count, 0, nonnegative=nonnegative) as induction:
            with induction.base() as base:
                p.assume(Lit(0) <= hi - lo)
                argument = _linear_equality(p, lo + 0 == lo)
                align = p.subst(p.refl(total(lo + 0, xs, threshold)), argument)
                empty = p.recursor_base(total, cut, threshold)
                base.finish(_linear_equality(p, p.goal, align, empty))
            with induction.step() as step:
                k = step.variable
                current_bound = p.assume(k + 1 <= hi - lo)
                previous_bound = p.linear(k <= hi - lo, using=[current_bound])
                previous = p.apply(step.hypothesis, previous_bound)
                at_least_zero = p.order("not_lt_le", k, 0, using=[step.nonnegative])
                below_slice_length = p.linear(k < hi - lo, using=[current_bound])
                element = p.order("seq_slice_at", xs, lo, hi, k,
                                  using=[valid_slice, p.and_intro(at_least_zero, below_slice_length)])
                cut_step = p.recursor_step(total, k, step.nonnegative, cut, threshold)
                reindexed = p.subst(cut_step, element)
                predecessor = lo + k
                with p.negate(~(predecessor < 0)) as original_nat:
                    original_nat.finish(p.linear(False, using=[original_nat.assumption, left_nonnegative, at_least_zero]))
                original_step = p.recursor_step(total, predecessor, original_nat.result, xs, threshold)
                argument = _linear_equality(p, lo + (k + 1) == predecessor + 1)
                align = p.subst(p.refl(total(lo + (k + 1), xs, threshold)), argument)
                step.finish(_linear_equality(p, p.goal, previous, reindexed, original_step, align))
        return induction.result

    @logos.theorem
    def full_slice(xs: Seq, lo: Int, hi: Int, threshold: Int):
        cut = _slice(xs, lo, hi)
        return _slice_bounds(xs, lo, hi) >> (
            total(length(cut), cut, threshold) == total(hi, xs, threshold) - total(lo, xs, threshold)
        )

    @full_slice.proof
    def prove_full(p, xs, lo, hi, threshold):
        valid_slice = p.assume(_slice_bounds(xs, lo, hi))
        ordered = valid_slice.left().right()
        cut = _slice(xs, lo, hi)
        count = hi - lo
        with p.negate(~(count < 0)) as natural:
            natural.finish(p.linear(False, using=[natural.assumption, ordered]))
        prefix = p.apply(slice_prefix, xs, lo, hi, count, threshold, valid_slice,
                         natural.result, p.order("le_refl", count))
        extent = p.order("seq_slice_len", xs, lo, hi, using=[valid_slice])
        shifted = p.subst(prefix, p.symm(extent))
        argument = _linear_equality(p, lo + count == hi)
        return p.subst(shifted, argument)

    slice_prefix.name = f"{total.name}_slice_prefix"
    full_slice.name = f"{total.name}_slice_full"
    return slice_prefix, full_slice
