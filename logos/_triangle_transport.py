"""Transport the right-half triangle onto the fold of its slice.

``_triangle_split`` defines the right half as the sum, over endpoints in
``[cut, cut + count)``, of the part of each row above the cut.  The recursive
source computes instead the triangle of ``slice(xs, cut, cut + count)``.  The
two agree because the row sum over ``[cut, hi)`` is the slice fold over the
same values, and the existing weighted slice law ``_slice_fold.slice_prefix``
transports a fold from the original sequence to the slice.

The bridge ``row_agrees_total`` changes a row fold indexed by an endpoint into
the value-threshold fold used by the weighted lemmas.  ``total_slice_stable``
and ``prefix_slice_stable`` show that the first ``count`` terms of a slice do
not depend on where the slice ends.  ``triangle_right_transport`` is the induction that
combines them.
"""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._prefix_fold import _constant_interval, _linear_equality
from logos._slice_fold import _slice_lemmas
from logos._triangle_split import _folds, _split_theorems
from logos.expr import Lit
from logos.sequence import _slice, _slice_bounds, length, nth

_WIDTH = 2_000_000_000


def _not_negative(p, lower, variable):
    with p.negate(~(variable < 0)) as natural:
        natural.finish(p.linear(False, using=[natural.assumption, lower]))
    return natural.result


_TERM_CACHE: dict[tuple[int, str], tuple] = {}
_TRANSPORT_CACHE: dict[tuple[int, str], tuple] = {}


def _transport_terms(*, factor, tag=None):
    """The folds, the threshold total and the slice laws for one family."""
    tag = tag or f"transport_{factor}"
    key = (factor, tag)
    if key not in _TERM_CACHE:
        row, prefix, cross, right = _folds(factor, tag)

        def weight(left, right_value):
            return (left - factor * right_value + _WIDTH - 1) // _WIDTH

        total, _ = _constant_interval(weight, name=f"{tag}_total", increment=1)
        slice_prefix, full_slice = _slice_lemmas(total)
        _TERM_CACHE[key] = (row, prefix, cross, right, total, slice_prefix, full_slice)
    return _TERM_CACHE[key]


def _transport(*, factor, tag=None):
    """Return the checked slice-transport laws for the triangle fold."""
    tag = tag or f"transport_{factor}"
    key = (factor, tag)
    if key not in _TRANSPORT_CACHE:
        _TRANSPORT_CACHE[key] = _build_transport(
            factor, tag, _transport_terms(factor=factor, tag=tag)
        )
    return _TRANSPORT_CACHE[key]


def _build_transport(factor, tag, terms):
    row, prefix, cross, right, total, slice_prefix, _full_slice = terms

    @logos.theorem
    def row_agrees_total(xs: Seq, hi: Int, endpoint: Int):
        return logos.chain(
            0 <= hi,
            row(hi, xs, endpoint) == total(hi, xs, nth(xs, endpoint)),
        )

    @row_agrees_total.proof
    def prove_row_agrees(p, xs, hi, endpoint):
        nonnegative = p.assume(0 <= hi)
        with p.induction(hi, 0, nonnegative=_not_negative(p, nonnegative, hi)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(row, xs, endpoint),
                    p.recursor_base(total, xs, nth(xs, endpoint)),
                ))
            with induction.step() as step:
                n = step.variable
                step.finish(_linear_equality(
                    p, p.goal, step.hypothesis,
                    p.recursor_step(row, n, step.nonnegative, xs, endpoint),
                    p.recursor_step(total, n, step.nonnegative, xs, nth(xs, endpoint)),
                ))
        return induction.result

    @logos.theorem
    def total_slice_stable(xs: Seq, lo: Int, hi1: Int, hi2: Int, count: Int, threshold: Int):
        return logos.chain(
            _slice_bounds(xs, lo, hi1), _slice_bounds(xs, lo, hi2),
            hi1 <= hi2, 0 <= count, count <= hi1 - lo,
            total(count, _slice(xs, lo, hi1), threshold)
            == total(count, _slice(xs, lo, hi2), threshold),
        )

    @total_slice_stable.proof
    def prove_total_stable(p, xs, lo, hi1, hi2, count, threshold):
        first_bounds = p.assume(_slice_bounds(xs, lo, hi1))
        second_bounds = p.assume(_slice_bounds(xs, lo, hi2))
        ordered = p.assume(hi1 <= hi2)
        nonnegative = p.assume(0 <= count)
        in_first = p.assume(count <= hi1 - lo)
        count_natural = _not_negative(p, nonnegative, count)
        in_second = p.linear(count <= hi2 - lo, using=[in_first, ordered])
        first = p.apply(slice_prefix, xs, lo, hi1, count, threshold,
                        first_bounds, count_natural, in_first)
        second = p.apply(slice_prefix, xs, lo, hi2, count, threshold,
                         second_bounds, count_natural, in_second)
        return p.trans(first, p.symm(second))

    @logos.theorem
    def prefix_slice_stable(xs: Seq, lo: Int, hi1: Int, hi2: Int, count: Int):
        return logos.chain(
            _slice_bounds(xs, lo, hi1), _slice_bounds(xs, lo, hi2),
            hi1 <= hi2, 0 <= count, count <= hi1 - lo,
            prefix(count, _slice(xs, lo, hi1)) == prefix(count, _slice(xs, lo, hi2)),
        )

    @prefix_slice_stable.proof
    def prove_prefix_stable(p, xs, lo, hi1, hi2, count):
        first_bounds = p.assume(_slice_bounds(xs, lo, hi1))
        second_bounds = p.assume(_slice_bounds(xs, lo, hi2))
        ordered = p.assume(hi1 <= hi2)
        nonnegative = p.assume(0 <= count)
        with p.induction(count, 0, nonnegative=_not_negative(p, nonnegative, count)) as induction:
            with induction.base() as base:
                p.assume(0 <= hi1 - lo)
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(prefix, _slice(xs, lo, hi1)),
                    p.recursor_base(prefix, _slice(xs, lo, hi2)),
                ))
            with induction.step() as step:
                m = step.variable
                successor_bound = p.assume(m + Lit(1) <= hi1 - lo)
                previous_bound = p.linear(m <= hi1 - lo, using=[successor_bound])
                hypothesis = p.apply(step.hypothesis, previous_bound)
                m_nonnegative = p.order("not_lt_le", m, 0, using=[step.nonnegative])
                first_element = p.order(
                    "seq_slice_at", xs, lo, hi1, m,
                    using=[first_bounds, p.and_intro(
                        m_nonnegative, p.linear(m < hi1 - lo, using=[successor_bound]))],
                )
                second_element = p.order(
                    "seq_slice_at", xs, lo, hi2, m,
                    using=[second_bounds, p.and_intro(
                        m_nonnegative,
                        p.linear(m < hi2 - lo, using=[successor_bound, ordered]))],
                )
                stable = p.apply(
                    total_slice_stable, xs, lo, hi1, hi2, m, nth(xs, lo + m),
                    first_bounds, second_bounds, ordered, m_nonnegative, previous_bound,
                )
                left = p.subst(
                    p.apply(row_agrees_total, _slice(xs, lo, hi1), m, m, m_nonnegative),
                    first_element,
                )
                right = p.subst(
                    p.apply(row_agrees_total, _slice(xs, lo, hi2), m, m, m_nonnegative),
                    second_element,
                )
                step.finish(_linear_equality(
                    p, p.goal, hypothesis,
                    p.recursor_step(prefix, m, step.nonnegative, _slice(xs, lo, hi1)),
                    p.recursor_step(prefix, m, step.nonnegative, _slice(xs, lo, hi2)),
                    left, stable, p.symm(right),
                ))
        return induction.result

    @logos.theorem
    def triangle_right_transport(xs: Seq, cut: Int, count: Int):
        return logos.chain(
            0 <= cut, 0 <= count, cut + count <= length(xs),
            right(count, xs, cut) == prefix(count, _slice(xs, cut, cut + count)),
        )

    @triangle_right_transport.proof
    def prove_right_transport(p, xs, cut, count):
        cut_nonnegative = p.assume(0 <= cut)
        count_nonnegative = p.assume(0 <= count)
        cut_natural = _not_negative(p, cut_nonnegative, cut)
        with p.induction(count, 0, nonnegative=_not_negative(p, count_nonnegative, count)) as induction:
            with induction.base() as base:
                p.assume(cut + Lit(0) <= length(xs))
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(right, xs, cut),
                    p.recursor_base(prefix, _slice(xs, cut, cut + Lit(0))),
                ))
            with induction.step() as step:
                k = step.variable
                bound = p.assume(cut + (k + 1) <= length(xs))
                previous_bound = p.linear(cut + k <= length(xs), using=[bound])
                hypothesis = p.apply(step.hypothesis, previous_bound)
                k_nonnegative = p.order("not_lt_le", k, 0, using=[step.nonnegative])
                k_natural = _not_negative(p, k_nonnegative, k)
                old = _slice(xs, cut, cut + k)
                new = _slice(xs, cut, cut + (k + 1))
                ordered = p.linear(cut + k <= cut + (k + 1))
                old_bounds = p.and_intro(
                    p.and_intro(cut_nonnegative, p.linear(cut <= cut + k, using=[k_nonnegative])),
                    previous_bound,
                )
                new_bounds = p.and_intro(
                    p.and_intro(cut_nonnegative, p.linear(cut <= cut + (k + 1), using=[k_nonnegative])),
                    bound,
                )
                stable = p.apply(
                    prefix_slice_stable, xs, cut, cut + k, cut + (k + 1), k,
                    old_bounds, new_bounds, ordered, k_nonnegative,
                    p.linear(k <= cut + k - cut),
                )
                threshold = nth(xs, cut + k)
                bridge_new = p.subst(
                    p.apply(row_agrees_total, new, k, k, k_nonnegative),
                    p.order("seq_slice_at", xs, cut, cut + (k + 1), k,
                            using=[new_bounds, p.and_intro(
                                k_nonnegative, p.linear(k < cut + (k + 1) - cut))]),
                )
                law = p.apply(
                    slice_prefix, xs, cut, cut + (k + 1), k, threshold,
                    new_bounds, k_natural, p.linear(k <= cut + (k + 1) - cut),
                )
                big_nonnegative = p.linear(0 <= cut + k, using=[cut_nonnegative, k_nonnegative])
                term = _linear_equality(
                    p,
                    row(k, new, k) == row(cut + k, xs, cut + k) - row(cut, xs, cut + k),
                    bridge_new, law,
                    p.apply(row_agrees_total, xs, cut + k, cut + k, big_nonnegative),
                    p.apply(row_agrees_total, xs, cut, cut + k, cut_nonnegative),
                )
                step.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_step(right, k, step.nonnegative, xs, cut),
                    p.recursor_step(prefix, k, step.nonnegative, new),
                    hypothesis, stable, term,
                ))
        return induction.result

    triangle_split = _split_theorems(row, prefix, cross, right)[0]

    @logos.theorem
    def triangle_compose(xs: Seq, cut: Int, count: Int):
        return logos.chain(
            0 <= cut, 0 <= count, cut + count <= length(xs),
            prefix(cut + count, xs)
            == prefix(cut, xs) + cross(count, xs, cut)
            + prefix(count, _slice(xs, cut, cut + count)),
        )

    @triangle_compose.proof
    def prove_compose(p, xs, cut, count):
        start = p.assume(0 <= cut)
        nonnegative = p.assume(0 <= count)
        bound = p.assume(cut + count <= length(xs))
        split = p.apply(triangle_split, xs, cut, count, start, nonnegative, bound)
        transport = p.apply(triangle_right_transport, xs, cut, count, start, nonnegative, bound)
        return _linear_equality(p, p.goal, split, transport)

    return (
        row_agrees_total, total_slice_stable, prefix_slice_stable,
        triangle_right_transport, triangle_compose,
    )
