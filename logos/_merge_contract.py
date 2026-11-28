"""The explicit bounded-order contract shared by the merge programs and proofs.

The contract is stated over integer indices and sequence reads, never over the
opaque ``Sorted`` atom, so every clause is a checked consequence of the input
order and of the emitted prefix.  The same expressions are used to *state* the
loop invariant and to *prove* the step lemmas; nothing is restated in a
different form between the two.
"""
from __future__ import annotations

from logos.expr import ForallNode, Lit, Var
from logos._merge_order import ordered
from logos.sequence import length, nth

_P = Var("prefix_p", int)
_Q = Var("prefix_q", int)
_L = Var("lower_p", int)


def prefix_start(prefix, xs, start):
    """Every emitted element is at most every remaining element of ``xs``."""
    return ForallNode(
        _P,
        ((Lit(0) <= _P) & (_P < length(prefix)))
        >> ForallNode(
            _Q,
            ((start <= _Q) & (_Q < length(xs))) >> (nth(prefix, _P) <= nth(xs, _Q)),
        ),
    )


def lower_start(left, right, i, j):
    """Every left element already passed is at most the current right head.

    The clause is guarded by ``j < len(right)`` because at loop exit the cursor
    may have reached the end of the right input, where the read has no value.
    """
    return (j < length(right)) >> ForallNode(
        _L, ((Lit(0) <= _L) & (_L < i)) >> (nth(left, _L) <= nth(right, j))
    )


def merge_bounds(left, right, merged, i, j):
    return (
        (Lit(0) <= i) & (i <= length(left))
        & (Lit(0) <= j) & (j <= length(right))
        & (length(merged) == i + j)
    )


def merge_invariant(left, right, merged, i, j):
    """The emitted-prefix invariant of the savings merge loop.

    ``ordered`` is the bounded order contract; the two ``prefix_start`` clauses
    say the emitted prefix is below both remaining suffixes; ``lower_start``
    records the comparisons already decided in favour of the left input.
    """
    return (
        merge_bounds(left, right, merged, i, j)
        & ordered(length(left), left)
        & ordered(length(right), right)
        & ordered(length(merged), merged)
        & prefix_start(merged, left, i)
        & prefix_start(merged, right, j)
        & lower_start(left, right, i, j)
    )


def merge_variant(left, right, i, j):
    return length(left) - i + length(right) - j


__all__ = [
    "ordered",
    "prefix_start",
    "lower_start",
    "merge_bounds",
    "merge_invariant",
    "merge_variant",
]
