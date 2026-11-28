"""Mathematical sum and author-side invariants for triangular enumeration."""
from __future__ import annotations

from logos._integer_source import _LoopTerms, _lower_integer_source
from logos.define import recursor
from logos.expr import ForallNode, Lit, Var
from logos.sequence import Seq, length, nth


_PRICE_LIMIT = 1_000_000_000
_INDICATOR_WIDTH = 2 * _PRICE_LIMIT
_LENGTH_LIMIT = 200_000


def _values_in_domain(xs):
    position = Var("price_position", int)
    in_range = (0 <= position) & (position < length(xs))
    value = nth(xs, position)
    return ForallNode(position, in_range >> ((1 <= value) & (value <= _PRICE_LIMIT)))


def _pair_sums(factor, orientation):
    """Fold over each row, then add each of the disjoint rows once.

    For increasing right endpoints, row j contains the left endpoints [0,j).
    For increasing left endpoints, row i uses the difference of two prefix
    sums to include exactly the right endpoints [i+1,len(xs)).
    """
    def indicator(xs, first, second):
        left = nth(xs, first)
        right = nth(xs, second)
        threshold = right if factor == 1 else factor * right
        return (left - threshold + _INDICATOR_WIDTH - 1) // _INDICATOR_WIDTH

    def term(index, previous, xs, endpoint):
        first, second = (index, endpoint) if orientation == "right" else (endpoint, index)
        return previous + indicator(xs, first, second)

    row = recursor("pair_row", lambda xs, endpoint: 0, term,
                   parameters={"xs": Seq, "endpoint": int})

    def row_end(xs, endpoint):
        return endpoint if orientation == "right" else length(xs)

    def row_start(endpoint):
        return Lit(0) if orientation == "right" else endpoint + 1

    def add_row(endpoint, previous, xs):
        return previous + (row(row_end(xs, endpoint), xs, endpoint) - row(row_start(endpoint), xs, endpoint))

    total = recursor("pair_total", lambda xs: 0, add_row, parameters={"xs": Seq})
    return row, total, row_start, row_end


def _pair_program(path, entry, *, variant, orientation, accumulator):
    if variant not in {"savings", "panel"} or orientation not in {"left", "right"}:
        raise ValueError("expected savings or panel and a left or right outer index")
    row, total, row_start, row_end = _pair_sums(1 if variant == "savings" else 2, orientation)

    def requires(xs):
        return (length(xs) <= _LENGTH_LIMIT) & _values_in_domain(xs)

    def outer(variables, index, first, limit, active_indices):
        xs = next(iter(variables.values()))
        return (first == 0) & (limit == length(xs)) & (0 <= index) & (index <= limit) & (
            variables[accumulator] == total(index, xs)
        ) & _values_in_domain(xs)

    def inner(variables, index, first, limit, active_indices):
        xs = next(iter(variables.values()))
        # The outer index and its range bound are unchanged by the inner loop.
        endpoint = variables[active_indices[-1]]
        outer_limit = variables["_logos_stop_0"]
        start = row_start(endpoint)
        return ((first == start) & (limit == row_end(xs, endpoint))
                & (start <= index) & (index <= limit) & (0 <= endpoint)
                & (endpoint < outer_limit) & (outer_limit == length(xs))
                & (variables[accumulator] == total(endpoint, xs) + (row(index, xs, endpoint) - row(start, xs, endpoint)))
                & _values_in_domain(xs))

    def decreases(variables, index, first, limit, active_indices):
        return limit - index

    return _lower_integer_source(
        path, entry, requires, lambda xs, result: result == total(length(xs), xs),
        (_LoopTerms(outer, decreases), _LoopTerms(inner, decreases)),
    )
