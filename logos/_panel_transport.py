"""Checked panel transfer for the factor-two comparison.

The rectangle theorem counts ``L[i] > S[j]``.  The panel predicate is
``L[i] > 2 * R[j]``.  This module proves the factor-two rectangle and its
transport directly, without a prose substitution and without a sequence-valued
map:

* ``rank2(n, R, q)`` counts ``2 * R[j] > q``;
* ``row2(l, R, x)`` counts ``x > 2 * R[j]``;
* the complement ``x > 2y`` or ``2y > x - 1`` keeps the threshold an integer,
  so the boundary ``x = 2y`` and odd ``x`` are exact;
* ``panel_rectangle_transport`` composes the same two one-half transport steps
  as the plain rectangle.
"""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._pair_contract import _PRICE_LIMIT, _values_in_domain
from logos._prefix_fold import _constant_interval, _linear_equality
from logos._rectangle_transport import _folds as _plain_folds, _indicator_complement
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
    return ForallNode(
        _QUERY, rank(bound, left, _QUERY) == rank(bound, right, _QUERY)
    )


_PANEL_TERM_CACHE = None


def _panel_terms():
    global _PANEL_TERM_CACHE
    if _PANEL_TERM_CACHE is not None:
        return _PANEL_TERM_CACHE
    weight1, rank1, *_ = _plain_folds()

    def weight2(value, threshold):
        return (2 * value - threshold + _WIDTH - 1) // _WIDTH

    rank2, _ = _constant_interval(weight2, name="panel_rank", increment=1)

    def row_weight2(value, threshold):
        return (threshold - 2 * value + _WIDTH - 1) // _WIDTH

    row2, _ = _constant_interval(row_weight2, name="panel_row", increment=1)

    rowsum2 = recursor(
        "panel_rowsum",
        lambda L, R, j: 0,
        lambda i, previous, L, R, j: previous + weight1(nth(L, i), 2 * nth(R, j)),
        parameters={"L": Seq, "R": Seq, "j": int},
    )
    colsum2 = recursor(
        "panel_colsum",
        lambda L, R, i: 0,
        lambda j, previous, L, R, i: previous + weight1(nth(L, i), 2 * nth(R, j)),
        parameters={"L": Seq, "R": Seq, "i": int},
    )
    rowmajor2 = recursor(
        "panel_rowmajor",
        lambda L, R, k: 0,
        lambda j, previous, L, R, k: previous + rowsum2(k, L, R, j),
        parameters={"L": Seq, "R": Seq, "k": int},
    )
    colmajor2 = recursor(
        "panel_colmajor",
        lambda L, R, l: 0,
        lambda i, previous, L, R, l: previous + colsum2(l, L, R, i),
        parameters={"L": Seq, "R": Seq, "l": int},
    )
    _PANEL_TERM_CACHE = (
        weight1, rank1, weight2, rank2, row2, rowsum2, colsum2, rowmajor2, colmajor2,
    )
    return _PANEL_TERM_CACHE


_PANEL_CACHE = None


def _panel_laws():
    global _PANEL_CACHE
    if _PANEL_CACHE is not None:
        return _PANEL_CACHE
    weight1, rank1, weight2, rank2, row2, rowsum2, colsum2, rowmajor2, colmajor2 = _panel_terms()
    indicator = _indicator_complement(weight1)

    @logos.theorem
    def row2_complement(R: Seq, x: Int, l: Int):
        return logos.chain(
            0 <= l, 1 <= x, x <= _LIMIT, _values_in_domain(R), l <= length(R),
            row2(l, R, x) == l - rank2(l, R, x - Lit(1)),
        )

    @row2_complement.proof
    def prove_row2(p, R, x, l):
        nonnegative = p.assume(0 <= l)
        x_low = p.assume(1 <= x)
        x_high = p.assume(x <= _LIMIT)
        domain = p.assume(_values_in_domain(R))
        with p.induction(l, 0, nonnegative=_not_negative(p, nonnegative, l)) as induction:
            with induction.base() as base:
                p.assume(Lit(0) <= length(R))
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(row2, R, x),
                    p.recursor_base(rank2, R, x - Lit(1)),
                ))
            with induction.step() as step:
                k = step.variable
                successor = p.assume(k + Lit(1) <= length(R))
                previous = p.linear(k <= length(R), using=[successor])
                hypothesis = p.apply(step.hypothesis, previous)
                at_least_zero = p.order("not_lt_le", k, 0, using=[step.nonnegative])
                inside = p.and_intro(at_least_zero, p.linear(k < length(R), using=[successor]))
                bounds = p.apply(domain, k, inside)
                element = p.apply(
                    indicator, x, 2 * nth(R, k), x_low, x_high,
                    p.linear(Lit(0) <= 2 * nth(R, k), using=[bounds.left()]),
                    p.linear(2 * nth(R, k) <= 2 * _LIMIT, using=[bounds.right()]),
                )
                row_step = p.recursor_step(row2, k, step.nonnegative, R, x)
                rank_step = p.recursor_step(rank2, k, step.nonnegative, R, x - Lit(1))
                step.finish(_linear_equality(
                    p, p.goal, row_step, rank_step, hypothesis, element,
                ))
        return induction.result

    @logos.theorem
    def rowsum2_agrees_rank1(L: Seq, R: Seq, k: Int, j: Int):
        return logos.chain(
            0 <= k, rowsum2(k, L, R, j) == rank1(k, L, 2 * nth(R, j)),
        )

    @rowsum2_agrees_rank1.proof
    def prove_rowsum(p, L, R, k, j):
        nonnegative = p.assume(0 <= k)
        with p.induction(k, 0, nonnegative=_not_negative(p, nonnegative, k)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(rowsum2, L, R, j),
                    p.recursor_base(rank1, L, 2 * nth(R, j)),
                ))
            with induction.step() as step:
                m = step.variable
                step.finish(_linear_equality(
                    p, p.goal, step.hypothesis,
                    p.recursor_step(rowsum2, m, step.nonnegative, L, R, j),
                    p.recursor_step(rank1, m, step.nonnegative, L, 2 * nth(R, j)),
                ))
        return induction.result

    @logos.theorem
    def colsum2_agrees_row2(L: Seq, R: Seq, i: Int, l: Int):
        return logos.chain(0 <= l, colsum2(l, L, R, i) == row2(l, R, nth(L, i)))

    @colsum2_agrees_row2.proof
    def prove_colsum2(p, L, R, i, l):
        nonnegative = p.assume(0 <= l)
        with p.induction(l, 0, nonnegative=_not_negative(p, nonnegative, l)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(colsum2, L, R, i),
                    p.recursor_base(row2, R, nth(L, i)),
                ))
            with induction.step() as step:
                j = step.variable
                step.finish(_linear_equality(
                    p, p.goal, step.hypothesis,
                    p.recursor_step(colsum2, j, step.nonnegative, L, R, i),
                    p.recursor_step(row2, j, step.nonnegative, R, nth(L, i)),
                ))
        return induction.result

    @logos.theorem
    def colmajor2_zero(L: Seq, R: Seq, k: Int):
        return logos.chain(0 <= k, colmajor2(k, L, R, Lit(0)) == 0)

    @colmajor2_zero.proof
    def prove_zero(p, L, R, k):
        nonnegative = p.assume(0 <= k)
        with p.induction(k, 0, nonnegative=_not_negative(p, nonnegative, k)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(p, p.goal, p.recursor_base(colmajor2, L, R, Lit(0))))
            with induction.step() as step:
                m = step.variable
                step.finish(_linear_equality(
                    p, p.goal, step.hypothesis,
                    p.recursor_step(colmajor2, m, step.nonnegative, L, R, Lit(0)),
                    p.recursor_base(colsum2, L, R, m),
                ))
        return induction.result

    @logos.theorem
    def column2_increment(L: Seq, R: Seq, k: Int, l: Int):
        return logos.chain(
            0 <= k, 0 <= l,
            colmajor2(k, L, R, l + Lit(1)) == colmajor2(k, L, R, l) + rowsum2(k, L, R, l),
        )

    @column2_increment.proof
    def prove_increment(p, L, R, k, l):
        nonnegative_k = p.assume(0 <= k)
        nonnegative_l = p.assume(0 <= l)
        l_natural = _not_negative(p, nonnegative_l, l)
        with p.induction(k, 0, nonnegative=_not_negative(p, nonnegative_k, k)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(colmajor2, L, R, l + Lit(1)),
                    p.recursor_base(colmajor2, L, R, l),
                    p.recursor_base(rowsum2, L, R, l),
                ))
            with induction.step() as step:
                m = step.variable
                step.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_step(colmajor2, m, step.nonnegative, L, R, l + Lit(1)),
                    step.hypothesis,
                    p.recursor_step(colsum2, l, l_natural, L, R, m),
                    p.recursor_step(rowsum2, m, step.nonnegative, L, R, l),
                    p.recursor_step(colmajor2, m, step.nonnegative, L, R, l),
                ))
        return induction.result

    @logos.theorem
    def panel_fubini(L: Seq, R: Seq, k: Int, l: Int):
        return logos.chain(
            0 <= k, 0 <= l,
            rowmajor2(l, L, R, k) == colmajor2(k, L, R, l),
        )

    @panel_fubini.proof
    def prove_fubini(p, L, R, k, l):
        nonnegative_k = p.assume(0 <= k)
        nonnegative_l = p.assume(0 <= l)
        with p.induction(l, 0, nonnegative=_not_negative(p, nonnegative_l, l)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(rowmajor2, L, R, k),
                    p.symm(p.apply(colmajor2_zero, L, R, k, nonnegative_k)),
                ))
            with induction.step() as step:
                n = step.variable
                increment = p.apply(column2_increment, L, R, k, n, nonnegative_k,
                                    p.order("not_lt_le", n, 0, using=[step.nonnegative]))
                step.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_step(rowmajor2, n, step.nonnegative, L, R, k),
                    step.hypothesis,
                    increment,
                ))
        return induction.result

    @logos.theorem
    def panel_left_transport(L: Seq, L2: Seq, R: Seq, k: Int, l: Int):
        return logos.chain(
            0 <= k, 0 <= l,
            _conserved(rank1, k, L, L2),
            rowmajor2(l, L, R, k) == rowmajor2(l, L2, R, k),
        )

    @panel_left_transport.proof
    def prove_left(p, L, L2, R, k, l):
        nonnegative_k = p.assume(0 <= k)
        nonnegative_l = p.assume(0 <= l)
        conserved = p.assume(_conserved(rank1, k, L, L2))
        with p.induction(l, 0, nonnegative=_not_negative(p, nonnegative_l, l)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(rowmajor2, L, R, k),
                    p.recursor_base(rowmajor2, L2, R, k),
                ))
            with induction.step() as step:
                n = step.variable
                left_sum = p.apply(rowsum2_agrees_rank1, L, R, k, n, nonnegative_k)
                right_sum = p.apply(rowsum2_agrees_rank1, L2, R, k, n, nonnegative_k)
                equal = p.apply(conserved, 2 * nth(R, n))
                step.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_step(rowmajor2, n, step.nonnegative, L, R, k),
                    step.hypothesis,
                    p.recursor_step(rowmajor2, n, step.nonnegative, L2, R, k),
                    left_sum, right_sum, equal,
                ))
        return induction.result

    @logos.theorem
    def panel_right_transport(L: Seq, R: Seq, R2: Seq, k: Int, l: Int):
        return logos.chain(
            0 <= k, 0 <= l, l <= length(R), l <= length(R2),
            _values_in_domain(L), _values_in_domain(R), _values_in_domain(R2),
            _conserved(rank2, l, R, R2), k <= length(L),
            colmajor2(k, L, R, l) == colmajor2(k, L, R2, l),
        )

    @panel_right_transport.proof
    def prove_right(p, L, R, R2, k, l):
        nonnegative_k = p.assume(0 <= k)
        nonnegative_l = p.assume(0 <= l)
        in_first = p.assume(l <= length(R))
        in_second = p.assume(l <= length(R2))
        domain_L = p.assume(_values_in_domain(L))
        domain_R = p.assume(_values_in_domain(R))
        domain_R2 = p.assume(_values_in_domain(R2))
        conserved = p.assume(_conserved(rank2, l, R, R2))
        with p.induction(k, 0, nonnegative=_not_negative(p, nonnegative_k, k)) as induction:
            with induction.base() as base:
                p.assume(Lit(0) <= length(L))
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(colmajor2, L, R, l),
                    p.recursor_base(colmajor2, L, R2, l),
                ))
            with induction.step() as step:
                m = step.variable
                successor = p.assume(m + Lit(1) <= length(L))
                hypothesis = p.apply(step.hypothesis, p.linear(m <= length(L), using=[successor]))
                first_row = p.apply(colsum2_agrees_row2, L, R, m, l, nonnegative_l)
                second_row = p.apply(colsum2_agrees_row2, L, R2, m, l, nonnegative_l)
                m_nonnegative = p.order("not_lt_le", m, 0, using=[step.nonnegative])
                m_bound = p.linear(m < length(L), using=[successor])
                element_bounds = p.apply(domain_L, m, p.and_intro(m_nonnegative, m_bound))
                first_value = p.apply(row2_complement, R, nth(L, m), l, nonnegative_l,
                                      element_bounds.left(), element_bounds.right(),
                                      domain_R, in_first)
                second_value = p.apply(row2_complement, R2, nth(L, m), l, nonnegative_l,
                                       element_bounds.left(), element_bounds.right(),
                                       domain_R2, in_second)
                equal = p.apply(conserved, nth(L, m) - Lit(1))
                step.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_step(colmajor2, m, step.nonnegative, L, R, l),
                    hypothesis,
                    p.recursor_step(colmajor2, m, step.nonnegative, L, R2, l),
                    first_row, second_row, first_value, second_value, equal,
                ))
        return induction.result

    @logos.theorem
    def panel_rectangle_transport(L: Seq, L2: Seq, R: Seq, R2: Seq):
        n = length(L)
        m = length(R)
        return logos.chain(
            n == length(L2), m == length(R2),
            _values_in_domain(L), _values_in_domain(L2),
            _values_in_domain(R), _values_in_domain(R2),
            _conserved(rank1, n, L, L2),
            _conserved(rank2, m, R, R2),
            colmajor2(n, L, R, m) == colmajor2(n, L2, R2, m),
        )

    @panel_rectangle_transport.proof
    def prove_transport(p, L, L2, R, R2):
        n = length(L)
        m = length(R)
        same_left = p.assume(n == length(L2))
        same_right = p.assume(m == length(R2))
        domain_L = p.assume(_values_in_domain(L))
        domain_L2 = p.assume(_values_in_domain(L2))
        domain_R = p.assume(_values_in_domain(R))
        domain_R2 = p.assume(_values_in_domain(R2))
        conserved_left = p.assume(_conserved(rank1, n, L, L2))
        conserved_right = p.assume(_conserved(rank2, m, R, R2))
        nonnegative_n = p.order("length_nonneg", L)
        nonnegative_m = p.order("length_nonneg", R)
        n_in_second = p.linear(n <= length(L2), using=[same_left])
        m_in_second = p.linear(m <= length(R2), using=[same_right])
        first = p.apply(panel_fubini, L, R, n, m, nonnegative_n, nonnegative_m)
        transported_left = p.apply(
            panel_left_transport, L, L2, R, n, m,
            nonnegative_n, nonnegative_m, conserved_left,
        )
        second = p.apply(panel_fubini, L2, R, n, m, nonnegative_n, nonnegative_m)
        transported_right = p.apply(
            panel_right_transport, L2, R, R2, n, m,
            nonnegative_n, nonnegative_m, p.order("le_refl", m), m_in_second,
            domain_L2, domain_R, domain_R2, conserved_right, n_in_second,
        )
        return _linear_equality(
            p, p.goal, first, transported_left, p.symm(second), transported_right,
        )

    _PANEL_CACHE = (
        row2_complement, rowsum2_agrees_rank1, colsum2_agrees_row2,
        colmajor2_zero, column2_increment, panel_fubini,
        panel_left_transport, panel_right_transport, panel_rectangle_transport,
    )
    return _PANEL_CACHE
