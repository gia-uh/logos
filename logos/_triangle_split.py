"""Checked triangle decomposition of a two-index comparison count at a cut.

The triangle ``T(0, n)`` counts pairs ``i < j < n`` whose values satisfy
``nth(xs, i) > factor * nth(xs, j)``.  Cutting at position ``cut`` splits it
into the internal left triangle, the internal right triangle and the
rectangular cross sum of pairs with ``i < cut <= j``.  The row fold is used
for the saved-count orientation, so the split is stated at the row cut:

    T(0, cut + count) = T(0, cut) + Cross(cut, count) + Right(cut, count).

``cross`` and ``right`` are row folds: ``cross`` adds the full row prefix at
``cut`` for every endpoint in the right half, while ``right`` adds the part of
each right-half row that lies above the cut.  Their difference with the full
row is the internal right triangle.  Connecting ``right`` to the fold of the
right slice is the transport step in ``_triangle_transport``.
"""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._prefix_fold import _linear_equality
from logos.define import recursor
from logos.expr import Lit
from logos.sequence import length, nth

_WIDTH = 2_000_000_000


_FOLD_CACHE: dict[tuple[int, str], tuple] = {}


def _folds(factor, tag):
    """Row, prefix, cross and right folds for a fixed comparator factor.

    The folds are cached by ``(factor, tag)`` so a transport module and a
    contract module can cite the same recursor atoms instead of rebuilding
    equal-looking functions that the kernel treats as distinct symbols.
    """
    key = (factor, tag)
    if key not in _FOLD_CACHE:
        _FOLD_CACHE[key] = _build_folds(factor, tag)
    return _FOLD_CACHE[key]


def _build_folds(factor, tag):
    if factor not in (1, 2):
        raise ValueError("the triangular comparator factor must be one or two")

    def weight(left, right):
        return (left - factor * right + _WIDTH - 1) // _WIDTH

    row = recursor(
        f"{tag}_row",
        lambda xs, endpoint: 0,
        lambda i, previous, xs, endpoint: previous + weight(nth(xs, i), nth(xs, endpoint)),
        parameters={"xs": Seq, "endpoint": int},
    )
    prefix = recursor(
        f"{tag}_prefix",
        lambda xs: 0,
        lambda j, previous, xs: previous + row(j, xs, j),
        parameters={"xs": Seq},
    )
    cross = recursor(
        f"{tag}_cross",
        lambda xs, cut: 0,
        lambda d, previous, xs, cut: previous + row(cut, xs, cut + d),
        parameters={"xs": Seq, "cut": int},
    )
    right = recursor(
        f"{tag}_right",
        lambda xs, cut: 0,
        lambda d, previous, xs, cut: previous + (
            row(cut + d, xs, cut + d) - row(cut, xs, cut + d)
        ),
        parameters={"xs": Seq, "cut": int},
    )
    return row, prefix, cross, right


def _not_negative(p, lower, variable):
    """Turn a proved ``0 <= variable`` into the ``~(variable < 0)`` form."""
    with p.negate(~(variable < 0)) as natural:
        natural.finish(p.linear(False, using=[natural.assumption, lower]))
    return natural.result


def _split_theorems(row, prefix, cross, right):
    """Build the split and its boundary and interior corollaries."""

    @logos.theorem
    def triangle_split(xs: Seq, cut: Int, count: Int):
        return logos.chain(
            0 <= cut,
            0 <= count,
            cut + count <= length(xs),
            prefix(cut + count, xs)
            == prefix(cut, xs) + cross(count, xs, cut) + right(count, xs, cut),
        )

    @triangle_split.proof
    def prove_triangle_split(p, xs, cut, count):
        start = p.assume(0 <= cut)
        count_nonnegative = p.assume(0 <= count)
        p.assume(cut + count <= length(xs))
        with p.induction(count, 0, nonnegative=_not_negative(p, count_nonnegative, count)) as induction:
            with induction.base() as base:
                zero_cross = p.recursor_base(cross, xs, cut)
                zero_right = p.recursor_base(right, xs, cut)
                shifted = _linear_equality(p, cut + Lit(0) == cut)
                aligned = p.symm(p.subst(p.refl(prefix(cut + Lit(0), xs)), shifted))
                base.finish(_linear_equality(p, p.goal, aligned, zero_cross, zero_right))
            with induction.step() as step:
                k = step.variable
                hypothesis = step.hypothesis
                aligned = _linear_equality(p, cut + (k + 1) == (cut + k) + 1)
                k_nonnegative = p.order("not_lt_le", k, 0, using=[step.nonnegative])
                combined = p.linear(0 <= cut + k, using=[start, k_nonnegative])
                with p.negate(~(cut + k < 0)) as natural:
                    natural.finish(p.linear(False, using=[natural.assumption, combined]))
                prefix_step = p.recursor_step(prefix, cut + k, natural.result, xs)
                prefix_step = p.subst(prefix_step, p.symm(aligned))
                cross_step = p.recursor_step(cross, k, step.nonnegative, xs, cut)
                right_step = p.recursor_step(right, k, step.nonnegative, xs, cut)
                step.finish(_linear_equality(p, p.goal, prefix_step, cross_step, right_step, hypothesis))
        return induction.result

    @logos.theorem
    def split_at_start(xs: Seq):
        empty = Lit(0)
        size = length(xs)
        return prefix(size, xs) == cross(size, xs, empty) + right(size, xs, empty)

    @split_at_start.proof
    def prove_split_at_start(p, xs):
        empty = Lit(0)
        size = length(xs)
        applied = p.apply(
            triangle_split, xs, empty, size,
            p.order("le_refl", empty), p.order("length_nonneg", xs),
            p.linear(empty + size <= size),
        )
        shifted = _linear_equality(p, empty + size == size)
        rewritten = p.subst(applied, shifted)
        erased = p.subst(rewritten, p.recursor_base(prefix, xs))
        return _linear_equality(p, p.goal, erased)

    @logos.theorem
    def split_at_end(xs: Seq):
        empty = Lit(0)
        size = length(xs)
        return prefix(size, xs) == prefix(size, xs) + cross(empty, xs, size) + right(empty, xs, size)

    @split_at_end.proof
    def prove_split_at_end(p, xs):
        empty = Lit(0)
        size = length(xs)
        applied = p.apply(
            triangle_split, xs, size, empty,
            p.order("length_nonneg", xs), p.order("le_refl", empty),
            p.linear(size + empty <= size),
        )
        shifted = _linear_equality(p, size + empty == size)
        rewritten = p.subst(applied, shifted)
        return _linear_equality(
            p, p.goal, rewritten,
            p.recursor_base(cross, xs, size), p.recursor_base(right, xs, size),
        )

    @logos.theorem
    def split_interior(xs: Seq, cut: Int):
        rest = length(xs) - cut
        return logos.chain(
            ~(cut < 0),
            ~(length(xs) < cut),
            prefix(length(xs), xs)
            == prefix(cut, xs) + cross(rest, xs, cut) + right(rest, xs, cut),
        )

    @split_interior.proof
    def prove_split_interior(p, xs, cut):
        start = p.assume(~(cut < 0))
        bound = p.assume(~(length(xs) < cut))
        size = length(xs)
        rest = size - cut
        cut_nonnegative = p.order("not_lt_le", cut, Lit(0), using=[start])
        cut_at_most = p.order("not_lt_le", size, cut, using=[bound])
        applied = p.apply(
            triangle_split, xs, cut, rest, cut_nonnegative,
            p.linear(0 <= rest, using=[cut_at_most]),
            p.linear(cut + rest <= size),
        )
        joined = _linear_equality(p, cut + rest == size)
        return p.subst(applied, joined)

    return triangle_split, split_at_start, split_at_end, split_interior


def _triangle_split(*, factor, tag=None):
    """Return the checked split and its boundary and interior corollaries."""
    row, prefix, cross, right = _folds(factor, tag or f"triangle_{factor}")
    return (
        row, prefix, cross, right,
        *_split_theorems(row, prefix, cross, right),
    )
