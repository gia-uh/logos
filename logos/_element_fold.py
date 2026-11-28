"""Derive the empty and singleton equations for a weighted integer fold."""
from __future__ import annotations

import logos
from logos import Int
from logos._prefix_fold import _linear_equality
from logos.expr import Lit
from logos.sequence import _empty, _singleton, length


def _element_lemmas(total, weight):
    @logos.theorem
    def empty_sum(threshold: Int):
        return total(length(_empty()), _empty(), threshold) == 0

    @empty_sum.proof
    def prove_empty(p, threshold):
        base = p.recursor_base(total, _empty(), threshold)
        extent = p.order("seq_empty_len")
        return p.subst(base, p.symm(extent))

    @logos.theorem
    def singleton_sum(value: Int, threshold: Int):
        return total(length(_singleton(value)), _singleton(value), threshold) == weight(value, threshold)

    @singleton_sum.proof
    def prove_singleton(p, value, threshold):
        single = _singleton(value)
        zero = Lit(0)
        base = p.recursor_base(total, single, threshold)
        step = p.recursor_step(total, zero, p.order("lt_irrefl", zero), single, threshold)
        literal = p.order("seq_singleton_at", value)
        increment = p.subst(step, literal)
        one = _linear_equality(p, zero + 1 == Lit(1))
        expected = p.order("seq_singleton_len", value)
        aligned = p.subst(p.subst(increment, one), p.symm(expected))
        return _linear_equality(p, p.goal, aligned, base)

    empty_sum.name = f"{total.name}_empty"
    singleton_sum.name = f"{total.name}_singleton"
    return empty_sum, singleton_sum
