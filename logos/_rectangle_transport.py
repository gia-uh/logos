"""Checked rectangular transport for a two-sequence comparison count.

The rectangle counts indexed pairs ``(i, j)`` with ``L[i] > S[j]``.  It is a
sum over both sequences, so it is transported through a permutation of either
side using only threshold-rank conservation.  No sortedness is used here.

The strict factor-two comparison ``L[i] > 2 * R[j]`` is represented by taking
``S = 2 * R`` and using the same strict comparison.  That keeps the complement
threshold an integer (``x - 1``) instead of a floor quotient, so the boundary
cases ``x = 2 * y`` and odd ``x`` are exact in the kernel's integer arithmetic.
"""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._pair_contract import _PRICE_LIMIT, _values_in_domain
from logos._prefix_fold import _constant_interval, _linear_equality
from logos.define import recursor
from logos.expr import ForallNode, Lit, Var
from logos.sequence import length, nth

_WIDTH = 2_000_000_000
_LIMIT = _PRICE_LIMIT
_QUERY = Var("query", int)


def _not_negative(p, lower, variable):
    with p.negate(~(variable < 0)) as natural:
        natural.finish(p.linear(False, using=[natural.assumption, lower]))
    return natural.result


def _conserved(rank, bound, left, right):
    """``forall q, rank(bound, left, q) = rank(bound, right, q)``."""
    return ForallNode(
        _QUERY, rank(bound, left, _QUERY) == rank(bound, right, _QUERY)
    )


def _folds():
    """The rank fold, the two row folds, and the two rectangle folds."""
    def weight(value, threshold):
        # 1 exactly when value > threshold, for the bounded exam values.
        return (value - threshold + _WIDTH - 1) // _WIDTH

    rank, _ = _constant_interval(weight, name="rectangle_rank", increment=1)

    row = recursor(
        "rectangle_row",
        lambda S, x: 0,
        lambda j, previous, S, x: previous + weight(x, nth(S, j)),
        parameters={"S": Seq, "x": int},
    )
    rowsum = recursor(
        "rectangle_rowsum",
        lambda L, S, j: 0,
        lambda i, previous, L, S, j: previous + weight(nth(L, i), nth(S, j)),
        parameters={"L": Seq, "S": Seq, "j": int},
    )
    colsum = recursor(
        "rectangle_colsum",
        lambda L, S, i: 0,
        lambda j, previous, L, S, i: previous + weight(nth(L, i), nth(S, j)),
        parameters={"L": Seq, "S": Seq, "i": int},
    )
    rowmajor = recursor(
        "rectangle_rowmajor",
        lambda L, S, k: 0,
        lambda j, previous, L, S, k: previous + rowsum(k, L, S, j),
        parameters={"L": Seq, "S": Seq, "k": int},
    )
    colmajor = recursor(
        "rectangle_colmajor",
        lambda L, S, l: 0,
        lambda i, previous, L, S, l: previous + colsum(l, L, S, i),
        parameters={"L": Seq, "S": Seq, "l": int},
    )
    return weight, rank, row, rowsum, colsum, rowmajor, colmajor


def _indicator_complement(weight):
    @logos.theorem
    def indicator_complement(x: Int, s: Int):
        return logos.chain(
            1 <= x, x <= _LIMIT, 0 <= s, s <= 2 * _LIMIT,
            weight(x, s) + weight(s, x - Lit(1)) == Lit(1),
        )

    @indicator_complement.proof
    def prove_indicator(p, x, s):
        x_low = p.assume(1 <= x)
        x_high = p.assume(x <= _LIMIT)
        s_low = p.assume(0 <= s)
        s_high = p.assume(s <= 2 * _LIMIT)
        width = Lit(_WIDTH)
        zero_width = p.linear(Lit(0) < width)
        one = Lit(1)
        zero = Lit(0)

        def divide_is(numerator, bit, lower, upper):
            return p.order("div_floor_interval", numerator, width, Lit(bit),
                           using=[zero_width, lower, upper])

        first_term = weight(x, s)
        second_term = weight(s, x - Lit(1))
        first = first_term.left
        second = second_term.left
        with p.cases(p.order("lt_decidable", s, x)) as cases:
            with cases.left() as taken:
                # x > s: the first indicator is one, the complement is zero.
                shifted = p.order("lt_succ_le", s, x, using=[taken])
                first_lower = p.linear(one * width <= first, using=[shifted])
                first_upper = p.linear(first < (Lit(1) + Lit(1)) * width, using=[x_high, s_low])
                first_value = divide_is(first, 1, first_lower, first_upper)
                second_upper = p.linear(second < (zero + one) * width, using=[shifted])
                second_lower = p.linear(zero * width <= second, using=[s_low, x_high])
                second_value = divide_is(second, 0, second_lower, second_upper)
                cases.finish(_linear_equality(p, p.goal, first_value, second_value))
            with cases.right() as not_taken:
                # x <= s: the first indicator is zero, the complement is one.
                x_le_s = p.order("not_lt_le", s, x, using=[not_taken])
                first_upper = p.linear(first < (zero + one) * width, using=[x_le_s])
                first_lower = p.linear(zero * width <= first, using=[x_low, s_high])
                first_value = divide_is(first, 0, first_lower, first_upper)
                second_lower = p.linear(one * width <= second, using=[x_le_s])
                second_upper = p.linear(second < (Lit(1) + Lit(1)) * width, using=[s_high, x_low])
                second_value = divide_is(second, 1, second_lower, second_upper)
                cases.finish(_linear_equality(p, p.goal, first_value, second_value))
        return cases.result

    return indicator_complement


def _row_complement(rank, row, indicator):
    @logos.theorem
    def row_complement(S: Seq, x: Int, n: Int):
        return logos.chain(
            0 <= n, 1 <= x, x <= _LIMIT, _values_in_domain(S), n <= length(S),
            row(n, S, x) == n - rank(n, S, x - Lit(1)),
        )

    @row_complement.proof
    def prove_row(p, S, x, n):
        nonnegative = p.assume(0 <= n)
        x_low = p.assume(1 <= x)
        x_high = p.assume(x <= _LIMIT)
        domain = p.assume(_values_in_domain(S))
        with p.induction(n, 0, nonnegative=_not_negative(p, nonnegative, n)) as induction:
            with induction.base() as base:
                p.assume(Lit(0) <= length(S))
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(row, S, x),
                    p.recursor_base(rank, S, x - Lit(1)),
                ))
            with induction.step() as step:
                k = step.variable
                successor = p.assume(k + Lit(1) <= length(S))
                previous = p.linear(k <= length(S), using=[successor])
                hypothesis = p.apply(step.hypothesis, previous)
                at_least_zero = p.order("not_lt_le", k, 0, using=[step.nonnegative])
                inside = p.and_intro(at_least_zero, p.linear(k < length(S), using=[successor]))
                bounds = p.apply(domain, k, inside)
                element = p.apply(
                    indicator, x, nth(S, k), x_low, x_high,
                    p.linear(Lit(0) <= nth(S, k), using=[bounds.left()]),
                    p.linear(nth(S, k) <= 2 * _LIMIT, using=[bounds.right()]),
                )
                row_step = p.recursor_step(row, k, step.nonnegative, S, x)
                rank_step = p.recursor_step(rank, k, step.nonnegative, S, x - Lit(1))
                step.finish(_linear_equality(
                    p, p.goal, row_step, rank_step, hypothesis, element,
                ))
        return induction.result

    return row_complement


_FOLDS_CACHE = None
_LAWS_CACHE = None


def _rectangle_folds():
    """The rectangle folds, built once per process."""
    global _FOLDS_CACHE
    if _FOLDS_CACHE is None:
        _FOLDS_CACHE = _folds()
    return _FOLDS_CACHE


def _rectangle_laws():
    global _LAWS_CACHE
    if _LAWS_CACHE is not None:
        return _LAWS_CACHE
    weight, rank, row, rowsum, colsum, rowmajor, colmajor = _rectangle_folds()
    indicator = _indicator_complement(weight)
    row_complement = _row_complement(rank, row, indicator)

    @logos.theorem
    def rowsum_agrees_rank(L: Seq, S: Seq, k: Int, j: Int):
        return logos.chain(0 <= k, rowsum(k, L, S, j) == rank(k, L, nth(S, j)))

    @rowsum_agrees_rank.proof
    def prove_rowsum(p, L, S, k, j):
        nonnegative = p.assume(0 <= k)
        with p.induction(k, 0, nonnegative=_not_negative(p, nonnegative, k)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(rowsum, L, S, j),
                    p.recursor_base(rank, L, nth(S, j)),
                ))
            with induction.step() as step:
                m = step.variable
                step.finish(_linear_equality(
                    p, p.goal, step.hypothesis,
                    p.recursor_step(rowsum, m, step.nonnegative, L, S, j),
                    p.recursor_step(rank, m, step.nonnegative, L, nth(S, j)),
                ))
        return induction.result

    @logos.theorem
    def colsum_agrees_row(L: Seq, S: Seq, i: Int, l: Int):
        return logos.chain(0 <= l, colsum(l, L, S, i) == row(l, S, nth(L, i)))

    @colsum_agrees_row.proof
    def prove_colsum(p, L, S, i, l):
        nonnegative = p.assume(0 <= l)
        with p.induction(l, 0, nonnegative=_not_negative(p, nonnegative, l)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(colsum, L, S, i),
                    p.recursor_base(row, S, nth(L, i)),
                ))
            with induction.step() as step:
                j = step.variable
                step.finish(_linear_equality(
                    p, p.goal, step.hypothesis,
                    p.recursor_step(colsum, j, step.nonnegative, L, S, i),
                    p.recursor_step(row, j, step.nonnegative, S, nth(L, i)),
                ))
        return induction.result

    @logos.theorem
    def colmajor_zero(L: Seq, S: Seq, k: Int):
        return logos.chain(0 <= k, colmajor(k, L, S, Lit(0)) == 0)

    @colmajor_zero.proof
    def prove_zero(p, L, S, k):
        nonnegative = p.assume(0 <= k)
        with p.induction(k, 0, nonnegative=_not_negative(p, nonnegative, k)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(p, p.goal, p.recursor_base(colmajor, L, S, Lit(0))))
            with induction.step() as step:
                m = step.variable
                step.finish(_linear_equality(
                    p, p.goal, step.hypothesis,
                    p.recursor_step(colmajor, m, step.nonnegative, L, S, Lit(0)),
                    p.recursor_base(colsum, L, S, m),
                ))
        return induction.result

    @logos.theorem
    def column_increment(L: Seq, S: Seq, k: Int, l: Int):
        return logos.chain(
            0 <= k, 0 <= l,
            colmajor(k, L, S, l + Lit(1)) == colmajor(k, L, S, l) + rowsum(k, L, S, l),
        )

    @column_increment.proof
    def prove_increment(p, L, S, k, l):
        nonnegative_k = p.assume(0 <= k)
        nonnegative_l = p.assume(0 <= l)
        l_natural = _not_negative(p, nonnegative_l, l)
        with p.induction(k, 0, nonnegative=_not_negative(p, nonnegative_k, k)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(colmajor, L, S, l + Lit(1)),
                    p.recursor_base(colmajor, L, S, l),
                    p.recursor_base(rowsum, L, S, l),
                ))
            with induction.step() as step:
                m = step.variable
                step.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_step(colmajor, m, step.nonnegative, L, S, l + Lit(1)),
                    step.hypothesis,
                    p.recursor_step(colsum, l, l_natural, L, S, m),
                    p.recursor_step(rowsum, m, step.nonnegative, L, S, l),
                    p.recursor_step(colmajor, m, step.nonnegative, L, S, l),
                ))
        return induction.result

    @logos.theorem
    def rectangle_fubini(L: Seq, S: Seq, k: Int, l: Int):
        return logos.chain(
            0 <= k, 0 <= l,
            rowmajor(l, L, S, k) == colmajor(k, L, S, l),
        )

    @rectangle_fubini.proof
    def prove_fubini(p, L, S, k, l):
        nonnegative_k = p.assume(0 <= k)
        nonnegative_l = p.assume(0 <= l)
        with p.induction(l, 0, nonnegative=_not_negative(p, nonnegative_l, l)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(rowmajor, L, S, k),
                    p.symm(p.apply(colmajor_zero, L, S, k, nonnegative_k)),
                ))
            with induction.step() as step:
                n = step.variable
                increment = p.apply(column_increment, L, S, k, n, nonnegative_k,
                                    p.order("not_lt_le", n, 0, using=[step.nonnegative]))
                step.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_step(rowmajor, n, step.nonnegative, L, S, k),
                    step.hypothesis,
                    increment,
                ))
        return induction.result

    @logos.theorem
    def left_transport(L: Seq, L2: Seq, S: Seq, k: Int, l: Int):
        return logos.chain(
            0 <= k, 0 <= l, k <= length(L), k <= length(L2),
            _conserved(rank, k, L, L2),
            rowmajor(l, L, S, k) == rowmajor(l, L2, S, k),
        )

    @left_transport.proof
    def prove_left(p, L, L2, S, k, l):
        nonnegative_k = p.assume(0 <= k)
        nonnegative_l = p.assume(0 <= l)
        in_first = p.assume(k <= length(L))
        in_second = p.assume(k <= length(L2))
        conserved = p.assume(_conserved(rank, k, L, L2))
        with p.induction(l, 0, nonnegative=_not_negative(p, nonnegative_l, l)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(rowmajor, L, S, k),
                    p.recursor_base(rowmajor, L2, S, k),
                ))
            with induction.step() as step:
                n = step.variable
                left_sum = p.apply(rowsum_agrees_rank, L, S, k, n, nonnegative_k)
                right_sum = p.apply(rowsum_agrees_rank, L2, S, k, n, nonnegative_k)
                equal = p.apply(conserved, nth(S, n))
                step.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_step(rowmajor, n, step.nonnegative, L, S, k),
                    step.hypothesis,
                    p.recursor_step(rowmajor, n, step.nonnegative, L2, S, k),
                    left_sum, right_sum, equal,
                ))
        return induction.result

    @logos.theorem
    def right_transport(L: Seq, S: Seq, S2: Seq, k: Int, l: Int):
        return logos.chain(
            0 <= k, 0 <= l, l <= length(S), l <= length(S2),
            _values_in_domain(L), _values_in_domain(S), _values_in_domain(S2),
            _conserved(rank, l, S, S2), k <= length(L),
            colmajor(k, L, S, l) == colmajor(k, L, S2, l),
        )

    @right_transport.proof
    def prove_right(p, L, S, S2, k, l):
        nonnegative_k = p.assume(0 <= k)
        nonnegative_l = p.assume(0 <= l)
        in_first = p.assume(l <= length(S))
        in_second = p.assume(l <= length(S2))
        domain_L = p.assume(_values_in_domain(L))
        domain_S = p.assume(_values_in_domain(S))
        domain_S2 = p.assume(_values_in_domain(S2))
        conserved = p.assume(_conserved(rank, l, S, S2))
        with p.induction(k, 0, nonnegative=_not_negative(p, nonnegative_k, k)) as induction:
            with induction.base() as base:
                p.assume(Lit(0) <= length(L))
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(colmajor, L, S, l),
                    p.recursor_base(colmajor, L, S2, l),
                ))
            with induction.step() as step:
                m = step.variable
                successor = p.assume(m + Lit(1) <= length(L))
                hypothesis = p.apply(step.hypothesis, p.linear(m <= length(L), using=[successor]))
                first_row = p.apply(colsum_agrees_row, L, S, m, l, nonnegative_l)
                second_row = p.apply(colsum_agrees_row, L, S2, m, l, nonnegative_l)
                m_nonnegative = p.order("not_lt_le", m, 0, using=[step.nonnegative])
                m_bound = p.linear(m < length(L), using=[successor])
                element_bounds = p.apply(domain_L, m, p.and_intro(m_nonnegative, m_bound))
                first_value = p.apply(row_complement, S, nth(L, m), l, nonnegative_l,
                                      element_bounds.left(), element_bounds.right(),
                                      domain_S, in_first)
                second_value = p.apply(row_complement, S2, nth(L, m), l, nonnegative_l,
                                       element_bounds.left(), element_bounds.right(),
                                       domain_S2, in_second)
                equal = p.apply(conserved, nth(L, m) - Lit(1))
                step.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_step(colmajor, m, step.nonnegative, L, S, l),
                    hypothesis,
                    p.recursor_step(colmajor, m, step.nonnegative, L, S2, l),
                    first_row, second_row, first_value, second_value, equal,
                ))
        return induction.result

    @logos.theorem
    def rectangle_transport(L: Seq, L2: Seq, S: Seq, S2: Seq):
        n = length(L)
        m = length(S)
        return logos.chain(
            n == length(L2), m == length(S2),
            _values_in_domain(L), _values_in_domain(L2),
            _values_in_domain(S), _values_in_domain(S2),
            _conserved(rank, n, L, L2),
            _conserved(rank, m, S, S2),
            colmajor(n, L, S, m) == colmajor(n, L2, S2, m),
        )

    @rectangle_transport.proof
    def prove_transport(p, L, L2, S, S2):
        n = length(L)
        m = length(S)
        same_left = p.assume(n == length(L2))
        same_right = p.assume(m == length(S2))
        domain_L = p.assume(_values_in_domain(L))
        domain_L2 = p.assume(_values_in_domain(L2))
        domain_S = p.assume(_values_in_domain(S))
        domain_S2 = p.assume(_values_in_domain(S2))
        conserved_left = p.assume(_conserved(rank, n, L, L2))
        conserved_right = p.assume(_conserved(rank, m, S, S2))
        nonnegative_n = p.order("length_nonneg", L)
        nonnegative_m = p.order("length_nonneg", S)
        left_in = p.linear(Lit(0) <= n, using=[nonnegative_n])
        right_in = p.linear(Lit(0) <= m, using=[nonnegative_m])
        n_in_second = p.linear(n <= length(L2), using=[same_left])
        m_in_second = p.linear(m <= length(S2), using=[same_right])
        first = p.apply(rectangle_fubini, L, S, n, m, nonnegative_n, nonnegative_m)
        transported_left = p.apply(
            left_transport, L, L2, S, n, m,
            nonnegative_n, nonnegative_m, p.order("le_refl", n), n_in_second,
            conserved_left,
        )
        second = p.apply(rectangle_fubini, L2, S, n, m, nonnegative_n, nonnegative_m)
        transported_right = p.apply(
            right_transport, L2, S, S2, n, m,
            nonnegative_n, nonnegative_m, p.order("le_refl", m), m_in_second,
            domain_L2, domain_S, domain_S2, conserved_right,
            n_in_second,
        )
        return _linear_equality(
            p, p.goal, first, transported_left, p.symm(second), transported_right,
        )

    _LAWS_CACHE = (
        indicator, row_complement, rowsum_agrees_rank, colsum_agrees_row,
        colmajor_zero, column_increment, rectangle_fubini, left_transport, right_transport,
        rectangle_transport,
    )
    return _LAWS_CACHE
