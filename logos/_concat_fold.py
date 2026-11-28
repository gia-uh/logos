"""Inductive additivity of elementwise folds across concatenation."""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._prefix_fold import _linear_equality
from logos.expr import Lit
from logos.sequence import _concat, length


def _concat_lemmas(total):
    @logos.theorem
    def left_prefix(xs: Seq, ys: Seq, count: Int, threshold: Int):
        return logos.chain(
            ~(count < 0), count <= length(xs),
            total(count, _concat(xs, ys), threshold) == total(count, xs, threshold),
        )

    @left_prefix.proof
    def prove_left(p, xs, ys, count, threshold):
        nonnegative = p.assume(~(count < 0))
        joined = _concat(xs, ys)
        with p.induction(count, 0, nonnegative=nonnegative) as induction:
            with induction.base() as base:
                p.assume(Lit(0) <= length(xs))
                first = p.recursor_base(total, joined, threshold)
                second = p.recursor_base(total, xs, threshold)
                base.finish(_linear_equality(p, p.goal, first, second))
            with induction.step() as step:
                k = step.variable
                in_left = p.assume(k + 1 <= length(xs))
                previous_bound = p.linear(k <= length(xs), using=[in_left])
                previous = p.apply(step.hypothesis, previous_bound)
                at_least_zero = p.order("not_lt_le", k, 0, using=[step.nonnegative])
                index_bound = p.linear(k < length(xs), using=[in_left])
                element = p.order("seq_concat_left_at", xs, ys, k,
                                  using=[p.and_intro(at_least_zero, index_bound)])
                original_step = p.recursor_step(total, k, step.nonnegative, joined, threshold)
                matched_step = p.subst(original_step, element)
                left_step = p.recursor_step(total, k, step.nonnegative, xs, threshold)
                step.finish(_linear_equality(p, p.goal, previous, matched_step, left_step))
        return induction.result

    @logos.theorem
    def right_prefix(xs: Seq, ys: Seq, count: Int, threshold: Int):
        return logos.chain(
            ~(count < 0), count <= length(ys),
            total(length(xs) + count, _concat(xs, ys), threshold)
            == total(length(xs), xs, threshold) + total(count, ys, threshold),
        )

    @right_prefix.proof
    def prove_right(p, xs, ys, count, threshold):
        nonnegative = p.assume(~(count < 0))
        joined = _concat(xs, ys)
        left_len = length(xs)
        length_nonnegative = p.order("length_nonneg", xs)
        with p.induction(count, 0, nonnegative=nonnegative) as induction:
            with induction.base() as base:
                p.assume(Lit(0) <= length(ys))
                with p.negate(~(left_len < 0)) as length_nat:
                    length_nat.finish(p.linear(False, using=[length_nat.assumption, length_nonnegative]))
                prefix = p.apply(left_prefix, xs, ys, left_len, threshold, length_nat.result,
                                 p.order("le_refl", left_len))
                index = _linear_equality(p, left_len + 0 == left_len)
                align = p.subst(p.refl(total(left_len + 0, joined, threshold)), index)
                empty = p.recursor_base(total, ys, threshold)
                base.finish(_linear_equality(p, p.goal, prefix, align, empty))
            with induction.step() as step:
                k = step.variable
                in_right = p.assume(k + 1 <= length(ys))
                previous_bound = p.linear(k <= length(ys), using=[in_right])
                previous = p.apply(step.hypothesis, previous_bound)
                at_least_zero = p.order("not_lt_le", k, 0, using=[step.nonnegative])
                index_bound = p.linear(k < length(ys), using=[in_right])
                element = p.order("seq_concat_right_at", xs, ys, k,
                                  using=[p.and_intro(at_least_zero, index_bound)])
                predecessor = left_len + k
                with p.negate(~(predecessor < 0)) as natural:
                    natural.finish(p.linear(False, using=[natural.assumption, length_nonnegative, at_least_zero]))
                original_step = p.recursor_step(total, predecessor, natural.result, joined, threshold)
                matched_step = p.subst(original_step, element)
                index = _linear_equality(p, left_len + (k + 1) == predecessor + 1)
                align = p.subst(p.refl(total(left_len + (k + 1), joined, threshold)), index)
                right_step = p.recursor_step(total, k, step.nonnegative, ys, threshold)
                step.finish(_linear_equality(p, p.goal, previous, matched_step, right_step, align))
        return induction.result

    left_prefix.name = f"{total.name}_concat_left_prefix"
    right_prefix.name = f"{total.name}_concat_right_prefix"
    return left_prefix, right_prefix


def _full_concat_lemma(total):
    _, right_prefix = _concat_lemmas(total)

    @logos.theorem
    def full_concat(xs: Seq, ys: Seq, threshold: Int):
        joined = _concat(xs, ys)
        return total(length(joined), joined, threshold) == total(length(xs), xs, threshold) + total(length(ys), ys, threshold)

    @full_concat.proof
    def prove_full(p, xs, ys, threshold):
        size = length(ys)
        nonnegative_size = p.order("length_nonneg", ys)
        with p.negate(~(size < 0)) as natural:
            natural.finish(p.linear(False, using=[natural.assumption, nonnegative_size]))
        by_parts = p.apply(right_prefix, xs, ys, size, threshold, natural.result, p.order("le_refl", size))
        summed_length = p.order("seq_concat_len", xs, ys)
        return p.subst(by_parts, p.symm(summed_length))

    full_concat.name = f"{total.name}_concat_full"
    return full_concat
