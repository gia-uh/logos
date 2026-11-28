"""Returned-count assembly for the savings and panel merges.

The recursive half ``sorted_savings`` returns ``before + across + after``.  The
two recursive calls contribute the two half triangles and ``combine_savings``
contributes a rectangle over the two sorted halves.  These lemmas connect the
three pieces to the triangle of the original input:

* ``left_prefix_stable`` -- the left half's triangle is the triangle of the
  leading slice;
* ``cross_as_rectangle`` -- the triangular cross fold is the rectangle of the
  two slices, at the cut for the row length and the split count for the column
  length;
* ``merge_total`` -- the assembly, with the rectangle transported from the two
  input halves to the two sorted returns.

The domain lemmas let the merge loop carry ``_values_in_domain`` on the emitted
prefix directly, without a provenance existential.
"""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._merge_contract import ordered
from logos._pair_contract import _PRICE_LIMIT, _values_in_domain
from logos._prefix_fold import _linear_equality
from logos.expr import ForallNode, Lit, Var
from logos.sequence import (
    _concat,
    _empty,
    _singleton,
    _slice,
    _slice_bounds,
    length,
    nth,
)

_LIMIT = _PRICE_LIMIT


def _not_negative(p, lower, variable):
    with p.negate(~(variable < 0)) as natural:
        natural.finish(p.linear(False, using=[natural.assumption, lower]))
    return natural.result


def _same_domain(xs):
    return _values_in_domain(xs)


def _rewrite_all(p, fact, equality):
    """Rewrite every occurrence of the equality's left side in a fact."""
    from logos.authoring import AuthoringFailure

    while True:
        try:
            fact = p.subst(fact, equality)
        except AuthoringFailure:
            return fact


def _domain_empty():
    """The empty sequence satisfies the value domain vacuously."""

    @logos.theorem
    def domain_empty():
        return _values_in_domain(_empty())

    @domain_empty.proof
    def prove_empty(p, price_position):
        inside = p.assume(
            (Lit(0) <= price_position) & (price_position < length(_empty()))
        )
        extent = p.order("seq_empty_len")
        empty_length = p.subst(inside.right(), extent)
        return p.ex_falso(p.linear(False, using=[empty_length, inside.left()]))

    return domain_empty


def _domain_singleton():
    """A value inside the price range gives a one-element domain."""

    @logos.theorem
    def domain_singleton(x: Int):
        return logos.chain(
            Lit(1) <= x, x <= _LIMIT, _values_in_domain(_singleton(x))
        )

    @domain_singleton.proof
    def prove_singleton(p, x):
        lower = p.assume(Lit(1) <= x)
        upper = p.assume(x <= _LIMIT)
        one = p.order("seq_singleton_len", x)
        with p.fix("price_position") as fixed:
            position = fixed.variable
            inside = p.assume((Lit(0) <= position) & (position < length(_singleton(x))))
            below_one = p.linear(position < Lit(0) + Lit(1), using=[inside.right(), one])
            at_most_zero = p.order("lt_add_one_le", position, Lit(0), using=[below_one])
            at_least_zero = inside.left()
            same = p.order("le_antisymm", position, Lit(0), using=[at_least_zero, at_most_zero])
            read = p.order("seq_singleton_at", x)
            read = p.subst(read, p.symm(same))
            value = nth(_singleton(x), position)
            fixed.finish(p.and_intro(
                p.linear(Lit(1) <= value, using=[lower, read]),
                p.linear(value <= _LIMIT, using=[upper, read]),
            ))
        return fixed.result

    return domain_singleton


def _domain_concat():
    """The concatenation of two bounded sequences is bounded."""

    @logos.theorem
    def domain_concat(first: Seq, second: Seq):
        return logos.chain(
            _values_in_domain(first), _values_in_domain(second),
            _values_in_domain(_concat(first, second)),
        )

    @domain_concat.proof
    def prove_concat(p, first, second):
        first_domain = p.assume(_values_in_domain(first))
        second_domain = p.assume(_values_in_domain(second))
        joined = _concat(first, second)
        joined_length = p.order("seq_concat_len", first, second)
        with p.fix("price_position") as fixed:
            position = fixed.variable
            inside = p.assume((Lit(0) <= position) & (position < length(joined)))
            position_nonnegative = inside.left()
            position_in_joined = inside.right()
            with p.cases(p.order("lt_decidable", position, length(first))) as cases:
                with cases.left() as before:
                    in_first = p.linear(position < length(first), using=[before])
                    bounds = p.apply(first_domain, position, p.and_intro(position_nonnegative, in_first))
                    read = p.order("seq_concat_left_at", first, second, position,
                                   using=[p.and_intro(position_nonnegative, in_first)])
                    value = nth(joined, position)
                    cases.finish(p.and_intro(
                        p.linear(Lit(1) <= value, using=[bounds.left(), read]),
                        p.linear(value <= _LIMIT, using=[bounds.right(), read]),
                    ))
                with cases.right() as not_before:
                    at_least = p.order("not_lt_le", position, length(first), using=[not_before])
                    offset = position - length(first)
                    offset_nonnegative = p.linear(Lit(0) <= offset, using=[at_least])
                    offset_below = p.linear(offset < length(second),
                                            using=[position_in_joined, joined_length])
                    bounds = p.apply(second_domain, offset,
                                     p.and_intro(offset_nonnegative, offset_below))
                    read = p.order("seq_concat_right_at", first, second, offset,
                                   using=[p.and_intro(offset_nonnegative, offset_below)])
                    shifted = _linear_equality(p, length(first) + offset == position)
                    read = p.subst(read, shifted)
                    value = nth(joined, position)
                    cases.finish(p.and_intro(
                        p.linear(Lit(1) <= value, using=[bounds.left(), read]),
                        p.linear(value <= _LIMIT, using=[bounds.right(), read]),
                    ))
            fixed.finish(cases.result)
        return fixed.result

    return domain_concat


def _domain_slice():
    """A slice of a bounded sequence is bounded."""

    @logos.theorem
    def domain_slice(xs: Seq, lo: Int, hi: Int):
        return logos.chain(
            _slice_bounds(xs, lo, hi), _values_in_domain(xs),
            _values_in_domain(_slice(xs, lo, hi)),
        )

    @domain_slice.proof
    def prove_slice(p, xs, lo, hi):
        bounds = p.assume(_slice_bounds(xs, lo, hi))
        source = p.assume(_values_in_domain(xs))
        valid = bounds.left()
        lo_nonnegative = valid.left()
        lo_at_most_hi = valid.right()
        hi_in_xs = bounds.right()
        part = _slice(xs, lo, hi)
        extent = p.order("seq_slice_len", xs, lo, hi, using=[bounds])
        with p.fix("price_position") as fixed:
            position = fixed.variable
            inside = p.assume((Lit(0) <= position) & (position < length(part)))
            position_nonnegative = inside.left()
            position_in_part = inside.right()
            below_extent = p.linear(position < hi - lo, using=[position_in_part, extent])
            index = lo + position
            index_nonnegative = p.linear(Lit(0) <= index, using=[lo_nonnegative, position_nonnegative])
            index_below = p.linear(index < length(xs), using=[below_extent, lo_at_most_hi, hi_in_xs])
            element = p.apply(source, index, p.and_intro(index_nonnegative, index_below))
            read = p.order("seq_slice_at", xs, lo, hi, position,
                           using=[bounds, p.and_intro(position_nonnegative, below_extent)])
            value = nth(part, position)
            fixed.finish(p.and_intro(
                p.linear(Lit(1) <= value, using=[element.left(), read]),
                p.linear(value <= _LIMIT, using=[element.right(), read]),
            ))
        return fixed.result

    return domain_slice


def _cross_rectangle(*, factor):
    """The triangular cross fold is a rectangle over the two slices.

    Both slices are fixed at the complete split ``(cut, cut + count)`` and the
    induction runs along the number of matching rows.  That keeps the slice
    arguments unchanged in the induction hypothesis; the single-row identity
    uses ``row_agrees_total``, the leading-slice law of the threshold fold, and
    the row/rank bridge.
    """
    from logos._panel_transport import _panel_laws, _panel_terms
    from logos._rectangle_transport import _rectangle_folds
    from logos._triangle_transport import _transport, _transport_terms

    tag = f"triangle_{factor}"
    row_agrees_total = _transport(factor=factor, tag=tag)[0]
    row, prefix, cross, _, total, slice_prefix, _ = _transport_terms(factor=factor, tag=tag)
    if factor == 1:
        rank, rowsum, rowmajor = (
            _rectangle_folds()[1], _rectangle_folds()[3], _rectangle_folds()[5],
        )
        from logos._rectangle_transport import _rectangle_laws

        rowsum_agrees = _rectangle_laws()[2]
    else:
        terms = _panel_terms()
        rank, rowsum, rowmajor = terms[1], terms[5], terms[7]
        rowsum_agrees = _panel_laws()[1]

    def threshold(argument):
        return argument if factor == 1 else Lit(factor) * argument

    @logos.theorem
    def total_agrees_rank(xs: Seq, cut: Int, q: Int):
        return logos.chain(
            Lit(0) <= cut,
            total(cut, xs, q) == rank(cut, xs, threshold(q)),
        )

    @total_agrees_rank.proof
    def prove_total_rank(p, xs, cut, q):
        nonnegative = p.assume(Lit(0) <= cut)
        with p.induction(cut, 0, nonnegative=_not_negative(p, nonnegative, cut)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(total, xs, q),
                    p.recursor_base(rank, xs, threshold(q)),
                ))
            with induction.step() as step:
                k = step.variable
                total_step = p.recursor_step(total, k, step.nonnegative, xs, q)
                if factor == 1:
                    argument = threshold(q)
                    commute = p.order("mul_comm", Lit(1), q)
                    unit = p.order("mul_one", q)
                    one_times = p.trans(commute, unit)
                    total_step = p.subst(total_step, one_times)
                step.finish(_linear_equality(
                    p, p.goal, step.hypothesis,
                    total_step,
                    p.recursor_step(rank, k, step.nonnegative, xs, threshold(q)),
                ))
        return induction.result

    @logos.theorem
    def row_split_agrees(xs: Seq, cut: Int, count: Int, k: Int):
        part = _slice(xs, Lit(0), cut)
        other = _slice(xs, cut, cut + count)
        return logos.chain(
            Lit(0) <= cut, Lit(0) <= count, cut + count <= length(xs),
            Lit(0) <= k, k < count,
            row(cut, xs, cut + k) == rowsum(cut, part, other, k),
        )

    @row_split_agrees.proof
    def prove_row_split(p, xs, cut, count, k):
        cut_nonnegative = p.assume(Lit(0) <= cut)
        count_nonnegative = p.assume(Lit(0) <= count)
        size_bound = p.assume(cut + count <= length(xs))
        k_nonnegative = p.assume(Lit(0) <= k)
        k_below = p.assume(k < count)
        part = _slice(xs, Lit(0), cut)
        other = _slice(xs, cut, cut + count)
        q = nth(xs, cut + k)
        # _slice_bounds(xs, 0, cut)
        left_bounds = p.and_intro(
            p.and_intro(p.order("le_refl", Lit(0)), cut_nonnegative),
            p.linear(cut <= length(xs), using=[count_nonnegative, size_bound]),
        )
        right_bounds = p.and_intro(
            p.and_intro(cut_nonnegative, p.linear(cut <= cut + count, using=[count_nonnegative])),
            size_bound,
        )
        k_natural = _not_negative(p, k_nonnegative, k)
        row_total = p.apply(row_agrees_total, xs, cut, cut + k, cut_nonnegative)
        transported = p.apply(
            slice_prefix, xs, Lit(0), cut, cut, q, left_bounds,
            _not_negative(p, cut_nonnegative, cut),
            p.linear(cut <= cut - Lit(0)),
        )
        shifted = _linear_equality(p, Lit(0) + cut == cut)
        transported = p.subst(transported, shifted)
        empty = p.recursor_base(total, xs, q)
        transported = _linear_equality(
            p, total(cut, part, q) == total(cut, xs, q),
            transported, empty,
        )
        bridge = p.apply(total_agrees_rank, part, cut, q, cut_nonnegative)
        read = p.order("seq_slice_at", xs, cut, cut + count, k,
                       using=[right_bounds, p.and_intro(
                           k_nonnegative,
                           p.linear(k < (cut + count) - cut, using=[k_below]))])
        counted = p.apply(rowsum_agrees, part, other, cut, k, cut_nonnegative)
        counted = p.subst(counted, read)
        return p.trans(
            p.trans(p.trans(row_total, p.symm(transported)), bridge),
            p.symm(counted),
        )

    @logos.theorem
    def cross_as_rowmajor_below(xs: Seq, cut: Int, count: Int, m: Int):
        part = _slice(xs, Lit(0), cut)
        other = _slice(xs, cut, cut + count)
        return logos.chain(
            Lit(0) <= cut, Lit(0) <= count, cut + count <= length(xs),
            Lit(0) <= m, m <= count,
            cross(m, xs, cut) == rowmajor(m, part, other, cut),
        )

    @cross_as_rowmajor_below.proof
    def prove_cross_below(p, xs, cut, count, m):
        cut_nonnegative = p.assume(Lit(0) <= cut)
        count_nonnegative = p.assume(Lit(0) <= count)
        size_bound = p.assume(cut + count <= length(xs))
        nonnegative = p.assume(Lit(0) <= m)
        part = _slice(xs, Lit(0), cut)
        other = _slice(xs, cut, cut + count)
        with p.induction(m, 0, nonnegative=_not_negative(p, nonnegative, m)) as induction:
            with induction.base() as base:
                p.assume(Lit(0) <= count)
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(cross, xs, cut),
                    p.recursor_base(rowmajor, part, other, cut),
                ))
            with induction.step() as step:
                k = step.variable
                bound = p.assume(k + Lit(1) <= count)
                previous_bound = p.linear(k <= count, using=[bound])
                hypothesis = p.apply(step.hypothesis, previous_bound)
                k_nonnegative = p.order("not_lt_le", k, 0, using=[step.nonnegative])
                cross_step = p.recursor_step(cross, k, step.nonnegative, xs, cut)
                rowmajor_step = p.recursor_step(rowmajor, k, step.nonnegative, part, other, cut)
                single = p.apply(
                    row_split_agrees, xs, cut, count, k,
                    cut_nonnegative, count_nonnegative, size_bound, k_nonnegative,
                    p.linear(k < count, using=[bound]),
                )
                step.finish(_linear_equality(
                    p, p.goal, cross_step, rowmajor_step, hypothesis, single,
                ))
        return induction.result

    @logos.theorem
    def cross_as_rectangle(xs: Seq, cut: Int, count: Int):
        part = _slice(xs, Lit(0), cut)
        other = _slice(xs, cut, cut + count)
        return logos.chain(
            Lit(0) <= cut, Lit(0) <= count, cut + count <= length(xs),
            cross(count, xs, cut) == rowmajor(count, part, other, cut),
        )

    @cross_as_rectangle.proof
    def prove_cross(p, xs, cut, count):
        cut_nonnegative = p.assume(Lit(0) <= cut)
        count_nonnegative = p.assume(Lit(0) <= count)
        size_bound = p.assume(cut + count <= length(xs))
        return p.apply(
            cross_as_rowmajor_below, xs, cut, count, count,
            cut_nonnegative, count_nonnegative, size_bound, count_nonnegative,
            p.order("le_refl", count),
        )

    return total_agrees_rank, row_split_agrees, cross_as_rowmajor_below, cross_as_rectangle


def _domain_pointwise():
    """Pointwise forms of the domain lemmas for source verification conditions."""
    from logos.authoring import Fact, _Scope

    @logos.theorem
    def domain_at(xs: Seq, position: Int):
        return logos.chain(
            _values_in_domain(xs), Lit(0) <= position, position < length(xs),
            (Lit(1) <= nth(xs, position)) & (nth(xs, position) <= _LIMIT),
        )

    @domain_at.proof
    def prove_at(p, xs, position):
        bounds = p.assume(_values_in_domain(xs))
        nonnegative = p.assume(Lit(0) <= position)
        inside = p.assume(position < length(xs))
        element = p.apply(bounds, position, p.and_intro(nonnegative, inside))
        return p.and_intro(element.left(), element.right())

    @logos.theorem
    def domain_concat_at(first: Seq, second: Seq, position: Int):
        joined = _concat(first, second)
        return logos.chain(
            _values_in_domain(first), _values_in_domain(second),
            Lit(0) <= position, position < length(joined),
            (Lit(1) <= nth(joined, position)) & (nth(joined, position) <= _LIMIT),
        )

    @domain_concat_at.proof
    def prove_concat_at(p, first, second, position):
        first_domain = p.assume(_values_in_domain(first))
        second_domain = p.assume(_values_in_domain(second))
        nonnegative = p.assume(Lit(0) <= position)
        inside = p.assume(position < length(_concat(first, second)))
        joined = _concat(first, second)
        joined_length = p.order("seq_concat_len", first, second)
        with p.cases(p.order("lt_decidable", position, length(first))) as cases:
            with cases.left() as before:
                in_first = p.linear(position < length(first), using=[before])
                bounds = p.apply(first_domain, position, p.and_intro(nonnegative, in_first))
                read = p.order("seq_concat_left_at", first, second, position,
                               using=[p.and_intro(nonnegative, in_first)])
                value = nth(joined, position)
                cases.finish(p.and_intro(
                    p.linear(Lit(1) <= value, using=[bounds.left(), read]),
                    p.linear(value <= _LIMIT, using=[bounds.right(), read]),
                ))
            with cases.right() as not_before:
                at_least = p.order("not_lt_le", position, length(first), using=[not_before])
                offset = position - length(first)
                offset_nonnegative = p.linear(Lit(0) <= offset, using=[at_least])
                offset_below = p.linear(offset < length(second),
                                        using=[inside, joined_length])
                bounds = p.apply(second_domain, offset,
                                 p.and_intro(offset_nonnegative, offset_below))
                read = p.order("seq_concat_right_at", first, second, offset,
                               using=[p.and_intro(offset_nonnegative, offset_below)])
                shifted = _linear_equality(p, length(first) + offset == position)
                read = p.subst(read, shifted)
                value = nth(joined, position)
                cases.finish(p.and_intro(
                    p.linear(Lit(1) <= value, using=[bounds.left(), read]),
                    p.linear(value <= _LIMIT, using=[bounds.right(), read]),
                ))
        return cases.result

    @logos.theorem
    def domain_singleton_at(x: Int, position: Int):
        part = _singleton(x)
        return logos.chain(
            Lit(1) <= x, x <= _LIMIT,
            Lit(0) <= position, position < length(part),
            (Lit(1) <= nth(part, position)) & (nth(part, position) <= _LIMIT),
        )

    @domain_singleton_at.proof
    def prove_singleton_at(p, x, position):
        lower = p.assume(Lit(1) <= x)
        upper = p.assume(x <= _LIMIT)
        nonnegative = p.assume(Lit(0) <= position)
        inside = p.assume(position < length(_singleton(x)))
        one = p.order("seq_singleton_len", x)
        below_one = p.linear(position < Lit(0) + Lit(1), using=[inside, one])
        at_most_zero = p.order("lt_add_one_le", position, Lit(0), using=[below_one])
        same = p.order("le_antisymm", position, Lit(0),
                       using=[nonnegative, at_most_zero])
        read = p.order("seq_singleton_at", x)
        read = p.subst(read, p.symm(same))
        value = nth(_singleton(x), position)
        return p.and_intro(
            p.linear(Lit(1) <= value, using=[lower, read]),
            p.linear(value <= _LIMIT, using=[upper, read]),
        )

    @logos.theorem
    def domain_slice_at(xs: Seq, lo: Int, hi: Int, position: Int):
        part = _slice(xs, lo, hi)
        return logos.chain(
            _slice_bounds(xs, lo, hi), _values_in_domain(xs),
            Lit(0) <= position, position < length(part),
            (Lit(1) <= nth(part, position)) & (nth(part, position) <= _LIMIT),
        )

    @domain_slice_at.proof
    def prove_slice_at(p, xs, lo, hi, position):
        bounds = p.assume(_slice_bounds(xs, lo, hi))
        source = p.assume(_values_in_domain(xs))
        nonnegative = p.assume(Lit(0) <= position)
        inside = p.assume(position < length(_slice(xs, lo, hi)))
        valid = bounds.left()
        lo_nonnegative = valid.left()
        lo_at_most_hi = valid.right()
        hi_in_xs = bounds.right()
        part = _slice(xs, lo, hi)
        extent = p.order("seq_slice_len", xs, lo, hi, using=[bounds])
        below_extent = p.linear(position < hi - lo, using=[inside, extent])
        index = lo + position
        index_nonnegative = p.linear(Lit(0) <= index, using=[lo_nonnegative, nonnegative])
        index_below = p.linear(index < length(xs), using=[below_extent, lo_at_most_hi, hi_in_xs])
        element = p.apply(source, index, p.and_intro(index_nonnegative, index_below))
        read = p.order("seq_slice_at", xs, lo, hi, position,
                       using=[bounds, p.and_intro(nonnegative, below_extent)])
        value = nth(part, position)
        return p.and_intro(
            p.linear(Lit(1) <= value, using=[element.left(), read]),
            p.linear(value <= _LIMIT, using=[element.right(), read]),
        )

    return (domain_at, domain_concat_at, domain_singleton_at, domain_slice_at)


def _left_prefix(factor=1):
    """The leading slice's triangle is the triangle of the visited prefix."""
    from logos._triangle_transport import _transport, _transport_terms

    tag = f"triangle_{factor}"
    row_agrees_total = _transport(factor=factor, tag=tag)[0]
    row, prefix, _, _, total, slice_prefix, _ = _transport_terms(
        factor=factor, tag=tag
    )

    @logos.theorem
    def left_prefix_below(xs: Seq, cut: Int, m: Int):
        part = _slice(xs, Lit(0), cut)
        return logos.chain(
            Lit(0) <= m, Lit(0) <= cut, cut <= length(xs),
            m <= cut,
            prefix(m, xs) == prefix(m, part),
        )

    @left_prefix_below.proof
    def prove_left_prefix(p, xs, cut, m):
        nonnegative = p.assume(Lit(0) <= m)
        cut_nonnegative = p.assume(Lit(0) <= cut)
        cut_in_xs = p.assume(cut <= length(xs))
        part = _slice(xs, Lit(0), cut)
        bounds = p.and_intro(
            p.and_intro(p.order("le_refl", Lit(0)), cut_nonnegative), cut_in_xs,
        )
        with p.induction(m, 0, nonnegative=_not_negative(p, nonnegative, m)) as induction:
            with induction.base() as base:
                p.assume(Lit(0) <= cut)
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(prefix, xs),
                    p.recursor_base(prefix, part),
                ))
            with induction.step() as step:
                k = step.variable
                bound = p.assume(k + Lit(1) <= cut)
                previous_bound = p.linear(k <= cut, using=[bound])
                hypothesis = p.apply(step.hypothesis, previous_bound)
                k_nonnegative = p.order("not_lt_le", k, 0, using=[step.nonnegative])
                k_below_cut = p.linear(k < cut, using=[bound])
                k_natural = _not_negative(p, k_nonnegative, k)
                left_step = p.recursor_step(prefix, k, step.nonnegative, xs)
                right_step = p.recursor_step(prefix, k, step.nonnegative, part)
                left_row = p.apply(row_agrees_total, xs, k, k, k_nonnegative)
                right_row = p.apply(row_agrees_total, part, k, k, k_nonnegative)
                element = p.order("seq_slice_at", xs, Lit(0), cut, k,
                                  using=[bounds, p.and_intro(
                                      k_nonnegative,
                                      p.linear(k < cut - Lit(0), using=[k_below_cut]))])
                shift = _linear_equality(p, Lit(0) + k == k)
                element = p.subst(element, shift)
                right_row = p.subst(right_row, element)
                threshold = nth(xs, k)
                transported = p.apply(
                    slice_prefix, xs, Lit(0), cut, k, threshold, bounds,
                    k_natural, p.linear(k <= cut - Lit(0), using=[previous_bound]),
                )
                shifted = _linear_equality(p, Lit(0) + k == k)
                transported = p.subst(transported, shifted)
                empty = p.recursor_base(total, xs, threshold)
                row_stable = _linear_equality(
                    p, row(k, xs, k) == row(k, part, k),
                    left_row, right_row, transported, empty,
                )
                step.finish(_linear_equality(
                    p, p.goal, left_step, right_step, hypothesis, row_stable,
                ))
        return induction.result

    @logos.theorem
    def left_prefix_stable(xs: Seq, cut: Int):
        part = _slice(xs, Lit(0), cut)
        return logos.chain(
            Lit(0) <= cut, cut <= length(xs),
            prefix(cut, xs) == prefix(cut, part),
        )

    @left_prefix_stable.proof
    def prove_stable(p, xs, cut):
        cut_nonnegative = p.assume(Lit(0) <= cut)
        cut_in_xs = p.assume(cut <= length(xs))
        applied = p.apply(
            left_prefix_below, xs, cut, cut,
            cut_nonnegative, cut_nonnegative, cut_in_xs, p.order("le_refl", cut),
        )
        return applied

    return left_prefix_below, left_prefix_stable


_DOMAIN_CACHE = None
_CROSS_CACHE: dict[int, tuple] = {}
_LEFT_CACHE: dict[int, tuple] = {}


def _cross_lemmas(factor):
    if factor not in _CROSS_CACHE:
        _CROSS_CACHE[factor] = _cross_rectangle(factor=factor)
    return _CROSS_CACHE[factor]


def _domain_lemmas():
    global _DOMAIN_CACHE
    if _DOMAIN_CACHE is None:
        _DOMAIN_CACHE = (
            _domain_empty(), _domain_singleton(), _domain_concat(), _domain_slice(),
            *_domain_pointwise(),
        )
    return _DOMAIN_CACHE


def _left_lemmas(factor=1):
    if factor not in _LEFT_CACHE:
        _LEFT_CACHE[factor] = _left_prefix(factor)
    return _LEFT_CACHE[factor]


def _prefix_small(factor):
    """Below length two the triangle prefix is zero."""
    from logos._triangle_split import _triangle_split

    row, prefix, cross, right, *_ = _triangle_split(factor=factor)

    @logos.theorem
    def triangle_prefix_small(xs: Seq):
        return logos.chain(
            length(xs) <= Lit(1),
            prefix(length(xs), xs) == Lit(0),
        )

    @triangle_prefix_small.proof
    def prove_small(p, xs):
        at_most_one = p.assume(length(xs) <= Lit(1))
        nonnegative = p.order("length_nonneg", xs)
        with p.cases(p.order("lt_decidable", length(xs), Lit(1))) as cases:
            with cases.left() as below_one:
                shifted = p.linear(length(xs) < Lit(0) + Lit(1), using=[below_one])
                at_most_zero = p.order("lt_add_one_le", length(xs), Lit(0), using=[shifted])
                same = p.order("le_antisymm", length(xs), Lit(0),
                               using=[nonnegative, at_most_zero])
                empty = p.recursor_base(prefix, xs)
                cases.finish(p.subst(empty, p.symm(same)))
            with cases.right() as not_below:
                at_least_one = p.order("not_lt_le", length(xs), Lit(1), using=[not_below])
                same = p.order("le_antisymm", length(xs), Lit(1),
                               using=[at_least_one, at_most_one])
                with p.negate(~(Lit(0) < 0)) as natural:
                    natural.finish(p.linear(False, using=[natural.assumption, p.order("le_refl", Lit(0))]))
                step = p.recursor_step(prefix, Lit(0), natural.result, xs)
                aligned = _linear_equality(p, Lit(0) + Lit(1) == Lit(1))
                step = p.subst(step, aligned)
                base = p.recursor_base(prefix, xs)
                zero_row = p.recursor_base(row, xs, Lit(0))
                one_step = _linear_equality(p, prefix(Lit(1), xs) == Lit(0),
                                            step, base, zero_row)
                shifted = p.subst(p.refl(prefix(length(xs), xs)), same)
                cases.finish(p.trans(p.symm(shifted), one_step))
        return cases.result

    return triangle_prefix_small


def _assembly(*, factor):
    """Assemble the returned count from the two half triangles and the cross."""
    from logos._panel_transport import _panel_laws, _panel_terms
    from logos._rectangle_transport import _rectangle_folds, _rectangle_laws
    from logos._triangle_split import _triangle_split
    from logos._triangle_transport import _transport

    tag = f"triangle_{factor}"
    row, prefix, cross, right, *_ = _triangle_split(factor=factor)
    transport = _transport(factor=factor, tag=tag)
    prefix_slice_stable = transport[2]
    triangle_compose = transport[4]
    left_lemmas = _left_lemmas(factor)
    left_prefix_stable = left_lemmas[1]
    cross_lemmas = _cross_lemmas(factor)
    cross_as_rectangle = cross_lemmas[3]

    if factor == 1:
        rank1, rowsum, colsum, rowmajor, colmajor = (
            _rectangle_folds()[1], _rectangle_folds()[3], _rectangle_folds()[4],
            _rectangle_folds()[5], _rectangle_folds()[6],
        )
        fubini = _rectangle_laws()[6]
        transport_both = _rectangle_laws()[9]
        rank_right = rank1
    else:
        terms = _panel_terms()
        rank1, rank2, rowsum, colsum, rowmajor, colmajor = (
            terms[1], terms[3], terms[5], terms[6], terms[7], terms[8],
        )
        fubini = _panel_laws()[5]
        transport_both = _panel_laws()[8]
        rank_right = rank2

    _QUERY = Var("query", int)

    def conserved(rank, source, output):
        bound = length(source)
        return ForallNode(
            _QUERY, rank(bound, source, _QUERY) == rank(bound, output, _QUERY)
        )

    @logos.theorem
    def merge_total(
        values: Seq,
        before: Int, across: Int, after: Int,
        left_out: Seq, right_out: Seq,
    ):
        cut = length(values) // Lit(2)
        count = length(values) - cut
        left_in = _slice(values, Lit(0), cut)
        right_in = _slice(values, cut, length(values))
        return logos.chain(
            Lit(0) <= cut,
            Lit(0) <= count,
            cut + count <= length(values),
            before == prefix(length(left_in), left_in),
            after == prefix(length(right_in), right_in),
            across == colmajor(length(left_out), left_out, right_out, length(right_out)),
            length(left_out) == length(left_in),
            length(right_out) == length(right_in),
            _values_in_domain(left_in), _values_in_domain(right_in),
            _values_in_domain(left_out), _values_in_domain(right_out),
            conserved(rank1, left_in, left_out),
            conserved(rank_right, right_in, right_out),
            (before + across) + after == prefix(length(values), values),
        )

    @merge_total.proof
    def prove_total(p, values, before, across, after, left_out, right_out):
        cut = length(values) // Lit(2)
        count = length(values) - cut
        left_in = _slice(values, Lit(0), cut)
        right_in = _slice(values, cut, length(values))
        cut_nonnegative = p.assume(Lit(0) <= cut)
        count_nonnegative = p.assume(Lit(0) <= count)
        size_bound = p.assume(cut + count <= length(values))
        before_eq = p.assume(before == prefix(length(left_in), left_in))
        after_eq = p.assume(after == prefix(length(right_in), right_in))
        across_eq = p.assume(
            across == colmajor(length(left_out), left_out, right_out, length(right_out))
        )
        left_out_length = p.assume(length(left_out) == length(left_in))
        right_out_length = p.assume(length(right_out) == length(right_in))
        left_in_domain = p.assume(_values_in_domain(left_in))
        right_in_domain = p.assume(_values_in_domain(right_in))
        left_out_domain = p.assume(_values_in_domain(left_out))
        right_out_domain = p.assume(_values_in_domain(right_out))
        left_conserved = p.assume(conserved(rank1, left_in, left_out))
        right_conserved = p.assume(conserved(rank_right, right_in, right_out))
        cut_in_values = p.linear(cut <= length(values), using=[count_nonnegative, size_bound])
        left_bounds = p.and_intro(
            p.and_intro(p.order("le_refl", Lit(0)), cut_nonnegative), cut_in_values,
        )
        right_bounds = p.and_intro(
            p.and_intro(cut_nonnegative, cut_in_values),
            p.order("le_refl", length(values)),
        )
        left_slice_length = p.order("seq_slice_len", values, Lit(0), cut,
                                    using=[left_bounds])
        left_length = _linear_equality(p, length(left_in) == cut, left_slice_length)
        right_slice_length = p.order("seq_slice_len", values, cut, length(values),
                                     using=[right_bounds])
        right_length = _linear_equality(p, length(right_in) == count, right_slice_length)
        before_eq = p.subst(before_eq, left_length)
        after_eq = p.subst(after_eq, right_length)
        total_length = _linear_equality(p, cut + count == length(values))
        compose = p.apply(
            triangle_compose, values, cut, count,
            cut_nonnegative, count_nonnegative, size_bound,
        )
        left_stable = p.apply(
            left_prefix_stable, values, cut, cut_nonnegative, cut_in_values,
        )
        compose_left = p.trans(left_stable, p.symm(before_eq))
        cross_rect = p.apply(
            cross_as_rectangle, values, cut, count,
            cut_nonnegative, count_nonnegative, size_bound,
        )
        cross_rect = p.subst(cross_rect, total_length)
        fubini_law = p.apply(
            fubini, left_in, right_in, cut, count, cut_nonnegative, count_nonnegative,
        )
        transported = p.apply(
            transport_both, left_in, left_out, right_in, right_out,
            p.symm(left_out_length), p.symm(right_out_length),
            left_in_domain, left_out_domain, right_in_domain, right_out_domain,
            left_conserved, right_conserved,
        )
        transported = _rewrite_all(p, transported, left_length)
        transported = _rewrite_all(p, transported, right_length)
        across_sym = p.symm(across_eq)
        across_sym = _rewrite_all(p, across_sym, left_out_length)
        across_sym = _rewrite_all(p, across_sym, left_length)
        across_sym = _rewrite_all(p, across_sym, right_out_length)
        across_sym = _rewrite_all(p, across_sym, right_length)
        cross_chain = p.trans(
            p.trans(p.trans(cross_rect, fubini_law), transported), across_sym,
        )
        middle_bounds = p.and_intro(
            p.and_intro(cut_nonnegative, p.linear(cut <= cut + count, using=[count_nonnegative])),
            size_bound,
        )
        right_stable = p.apply(
            prefix_slice_stable, values, cut, cut + count, length(values), count,
            middle_bounds, right_bounds, size_bound, count_nonnegative,
            p.linear(count <= (cut + count) - cut, using=[count_nonnegative]),
        )
        right_stable = p.subst(right_stable, total_length)
        compose_right = p.trans(right_stable, p.symm(after_eq))
        aligned = _rewrite_all(p, compose, total_length)
        rewritten = p.subst(aligned, compose_left)
        rewritten = p.subst(rewritten, cross_chain)
        rewritten = p.subst(rewritten, compose_right)
        return p.symm(rewritten)

    @logos.theorem
    def merge_total_reordered(
        values: Seq,
        before: Int, across: Int, after: Int,
        left_out: Seq, right_out: Seq,
    ):
        cut = length(values) // Lit(2)
        count = length(values) - cut
        left_in = _slice(values, Lit(0), cut)
        right_in = _slice(values, cut, length(values))
        return logos.chain(
            Lit(0) <= cut,
            Lit(0) <= count,
            cut + count <= length(values),
            before == prefix(length(left_in), left_in),
            after == prefix(length(right_in), right_in),
            across == colmajor(length(left_out), left_out, right_out, length(right_out)),
            length(left_out) == length(left_in),
            length(right_out) == length(right_in),
            _values_in_domain(left_in), _values_in_domain(right_in),
            _values_in_domain(left_out), _values_in_domain(right_out),
            conserved(rank1, left_in, left_out),
            conserved(rank_right, right_in, right_out),
            before + after + across == prefix(length(values), values),
        )

    @merge_total_reordered.proof
    def prove_reordered(p, values, before, across, after, left_out, right_out):
        cut = length(values) // Lit(2)
        count = length(values) - cut
        left_in = _slice(values, Lit(0), cut)
        right_in = _slice(values, cut, length(values))
        assumed = (
            p.assume(Lit(0) <= cut),
            p.assume(Lit(0) <= count),
            p.assume(cut + count <= length(values)),
            p.assume(before == prefix(length(left_in), left_in)),
            p.assume(after == prefix(length(right_in), right_in)),
            p.assume(across == colmajor(length(left_out), left_out,
                                        right_out, length(right_out))),
            p.assume(length(left_out) == length(left_in)),
            p.assume(length(right_out) == length(right_in)),
            p.assume(_values_in_domain(left_in)),
            p.assume(_values_in_domain(right_in)),
            p.assume(_values_in_domain(left_out)),
            p.assume(_values_in_domain(right_out)),
            p.assume(conserved(rank1, left_in, left_out)),
            p.assume(conserved(rank_right, right_in, right_out)),
        )
        direct = p.apply(merge_total, values, before, across, after,
                         left_out, right_out, *assumed)
        return _linear_equality(p, p.goal, direct)

    return merge_total, merge_total_reordered


_TOTAL_CACHE: dict[int, object] = {}
_SMALL_CACHE: dict[int, object] = {}


def _merge_total_lemma(factor):
    if factor not in _TOTAL_CACHE:
        _TOTAL_CACHE[factor] = _assembly(factor=factor)
    return _TOTAL_CACHE[factor][0]


def _merge_total_reordered_lemma(factor):
    if factor not in _TOTAL_CACHE:
        _TOTAL_CACHE[factor] = _assembly(factor=factor)
    return _TOTAL_CACHE[factor][1]


def _prefix_small_lemma(factor):
    if factor not in _SMALL_CACHE:
        _SMALL_CACHE[factor] = _prefix_small(factor)
    return _SMALL_CACHE[factor]

