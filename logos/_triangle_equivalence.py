"""Finite row/column equivalence for the triangular comparison count.

The direct source loops traverse the same triangle in two orders.  The
savings loop fixes the right endpoint and scans the left side of each row;
the panel loop fixes the left endpoint and scans the right side of each
column.  This module proves, by finite induction, that the two traversals
of the same predicate agree.

Two results are checked here.  ``rectangle_fubini`` swaps the two finite
sums of a rectangle.  ``triangle_row_column`` repeats the double-counting
recurrence on the triangle itself: adding endpoint ``n`` adds the same row
``sum_{i<n} w(i, n)`` to both the row-major prefix fold and the column-major
prefix fold, so the two totals agree at every bound.
"""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._prefix_fold import _linear_equality
from logos.define import recursor
from logos.expr import Lit
from logos.sequence import nth

_WIDTH = 2_000_000_000


def _not_negative(p, lower, variable):
    with p.negate(~(variable < 0)) as natural:
        natural.finish(p.linear(False, using=[natural.assumption, lower]))
    return natural.result


def _equivalence(*, factor):
    """Return the checked rectangle and triangle row/column laws."""
    from logos._triangle_split import _folds as triangle_folds

    row, prefix, _, _ = triangle_folds(factor, f"equivalence_{factor}")
    tag = f"equivalence_{factor}"

    def weight(left, right):
        return (left - factor * right + _WIDTH - 1) // _WIDTH

    rowsum = recursor(
        f"{tag}_rowsum",
        lambda xs, j: 0,
        lambda i, previous, xs, j: previous + weight(nth(xs, i), nth(xs, j)),
        parameters={"xs": Seq, "j": int},
    )
    colsum = recursor(
        f"{tag}_colsum",
        lambda xs, i: 0,
        lambda j, previous, xs, i: previous + weight(nth(xs, i), nth(xs, j)),
        parameters={"xs": Seq, "i": int},
    )
    rowmajor = recursor(
        f"{tag}_rowmajor",
        lambda xs, k: 0,
        lambda l, previous, xs, k: previous + rowsum(k, xs, l),
        parameters={"xs": Seq, "k": int},
    )
    colmajor = recursor(
        f"{tag}_colmajor",
        lambda xs, l: 0,
        lambda k, previous, xs, l: previous + colsum(l, xs, k),
        parameters={"xs": Seq, "l": int},
    )
    tcol = recursor(
        f"{tag}_tcol",
        lambda xs, n: 0,
        lambda k, previous, xs, n: previous + (colsum(n, xs, k) - colsum(k + 1, xs, k)),
        parameters={"xs": Seq, "n": int},
    )

    @logos.theorem
    def colmajor_zero(xs: Seq, k: Int):
        return logos.chain(0 <= k, colmajor(k, xs, Lit(0)) == 0)

    @colmajor_zero.proof
    def prove_colmajor_zero(p, xs, k):
        k_nonneg = p.assume(0 <= k)
        with p.induction(k, 0, nonnegative=_not_negative(p, k_nonneg, k)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(p, p.goal, p.recursor_base(colmajor, xs, Lit(0))))
            with induction.step() as step:
                n = step.variable
                step.finish(_linear_equality(
                    p, p.goal, step.hypothesis,
                    p.recursor_step(colmajor, n, step.nonnegative, xs, Lit(0)),
                    p.recursor_base(colsum, xs, n),
                ))
        return induction.result

    @logos.theorem
    def column_increment(xs: Seq, k: Int, l: Int):
        return logos.chain(
            0 <= k, 0 <= l,
            colmajor(k, xs, l + Lit(1)) == colmajor(k, xs, l) + rowsum(k, xs, l),
        )

    @column_increment.proof
    def prove_column_increment(p, xs, k, l):
        k_nonneg = p.assume(0 <= k)
        l_nonneg = p.assume(0 <= l)
        l_natural = _not_negative(p, l_nonneg, l)
        with p.induction(k, 0, nonnegative=_not_negative(p, k_nonneg, k)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(colmajor, xs, l + Lit(1)),
                    p.recursor_base(colmajor, xs, l),
                    p.recursor_base(rowsum, xs, l),
                ))
            with induction.step() as step:
                n = step.variable
                step.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_step(colmajor, n, step.nonnegative, xs, l + Lit(1)),
                    step.hypothesis,
                    p.recursor_step(colsum, l, l_natural, xs, n),
                    p.recursor_step(rowsum, n, step.nonnegative, xs, l),
                    p.recursor_step(colmajor, n, step.nonnegative, xs, l),
                ))
        return induction.result

    @logos.theorem
    def rectangle_fubini(xs: Seq, k: Int, l: Int):
        return logos.chain(
            0 <= k, 0 <= l,
            rowmajor(l, xs, k) == colmajor(k, xs, l),
        )

    @rectangle_fubini.proof
    def prove_fubini(p, xs, k, l):
        k_nonneg = p.assume(0 <= k)
        l_nonneg = p.assume(0 <= l)
        with p.induction(l, 0, nonnegative=_not_negative(p, l_nonneg, l)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(rowmajor, xs, k),
                    p.symm(p.apply(colmajor_zero, xs, k, k_nonneg)),
                ))
            with induction.step() as step:
                n = step.variable
                increment = p.apply(
                    column_increment, xs, k, n, k_nonneg,
                    p.order("not_lt_le", n, 0, using=[step.nonnegative]),
                )
                step.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_step(rowmajor, n, step.nonnegative, xs, k),
                    step.hypothesis,
                    increment,
                ))
        return induction.result

    @logos.theorem
    def rowsum_agrees_row(xs: Seq, k: Int, l: Int):
        return logos.chain(0 <= k, rowsum(k, xs, l) == row(k, xs, l))

    @rowsum_agrees_row.proof
    def prove_rowsum_agrees(p, xs, k, l):
        k_nonneg = p.assume(0 <= k)
        with p.induction(k, 0, nonnegative=_not_negative(p, k_nonneg, k)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(rowsum, xs, l),
                    p.recursor_base(row, xs, l),
                ))
            with induction.step() as step:
                n = step.variable
                step.finish(_linear_equality(
                    p, p.goal, step.hypothesis,
                    p.recursor_step(rowsum, n, step.nonnegative, xs, l),
                    p.recursor_step(row, n, step.nonnegative, xs, l),
                ))
        return induction.result

    @logos.theorem
    def column_triangle_increment(xs: Seq, k: Int, n: Int):
        return logos.chain(
            0 <= k, 0 <= n, k <= n,
            tcol(k, xs, n + Lit(1)) == tcol(k, xs, n) + rowsum(k, xs, n),
        )

    @column_triangle_increment.proof
    def prove_increment(p, xs, k, n):
        k_nonneg = p.assume(0 <= k)
        n_nonneg = p.assume(0 <= n)
        n_natural = _not_negative(p, n_nonneg, n)
        with p.induction(k, 0, nonnegative=_not_negative(p, k_nonneg, k)) as induction:
            with induction.base() as base:
                p.assume(Lit(0) <= n)
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(tcol, xs, n + Lit(1)),
                    p.recursor_base(tcol, xs, n),
                    p.recursor_base(rowsum, xs, n),
                ))
            with induction.step() as step:
                m = step.variable
                in_range = p.assume(m + Lit(1) <= n)
                hypothesis = p.apply(step.hypothesis, p.linear(m <= n, using=[in_range]))
                step.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_step(tcol, m, step.nonnegative, xs, n + Lit(1)),
                    hypothesis,
                    p.recursor_step(colsum, n, n_natural, xs, m),
                    p.recursor_step(tcol, m, step.nonnegative, xs, n),
                    p.recursor_step(rowsum, m, step.nonnegative, xs, n),
                ))
        return induction.result

    @logos.theorem
    def triangle_row_column(xs: Seq, n: Int):
        return logos.chain(0 <= n, prefix(n, xs) == tcol(n, xs, n))

    @triangle_row_column.proof
    def prove_equal(p, xs, n):
        n_nonneg = p.assume(0 <= n)
        with p.induction(n, 0, nonnegative=_not_negative(p, n_nonneg, n)) as induction:
            with induction.base() as base:
                base.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_base(prefix, xs),
                    p.recursor_base(tcol, xs, Lit(0)),
                ))
            with induction.step() as step:
                m = step.variable
                m_nonneg = p.order("not_lt_le", m, 0, using=[step.nonnegative])
                step.finish(_linear_equality(
                    p, p.goal,
                    p.recursor_step(prefix, m, step.nonnegative, xs),
                    step.hypothesis,
                    p.recursor_step(tcol, m, step.nonnegative, xs, m + Lit(1)),
                    p.apply(column_triangle_increment, xs, m, m,
                            m_nonneg, m_nonneg, p.order("le_refl", m)),
                    p.apply(rowsum_agrees_row, xs, m, m, m_nonneg),
                ))
        return induction.result

    return colmajor_zero, column_increment, rectangle_fubini, rowsum_agrees_row, column_triangle_increment, triangle_row_column
