"""Checked panel loop lemmas: the threshold scan counts the right column.

The panel inner loop advances ``j`` while ``x > 2 * right[j]``.  With ``right``
ordered, the exit cursor is exactly ``row2(len(right), right, x)``, the count of
right elements below ``x`` at factor two.  The outer loop adds that column for
each left element, so its counter is the column-major panel rectangle.
"""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._merge_contract import ordered
from logos._panel_transport import _panel_laws, _panel_terms
from logos._pair_contract import _PRICE_LIMIT, _values_in_domain
from logos._prefix_fold import _interval_lemma, _linear_equality
from logos.expr import ForallNode, Lit, Var
from logos.sequence import length, nth

_WIDTH = 2_000_000_000
_LIMIT = _PRICE_LIMIT
_POSITION = Var("position", int)


def _not_negative(p, lower, variable):
    with p.negate(~(variable < 0)) as natural:
        natural.finish(p.linear(False, using=[natural.assumption, lower]))
    return natural.result


def _not_less(p, upper, lower, lower_at_most):
    with p.negate(~(upper < lower)) as strict:
        strict.finish(p.linear(False, using=[strict.assumption, lower_at_most]))
    return strict.result


def _row_weight(value, threshold):
    return (threshold - 2 * value + _WIDTH - 1) // _WIDTH


def _prefix_below(right, x, j):
    return ForallNode(
        _POSITION,
        ((Lit(0) <= _POSITION) & (_POSITION < j)) >> (x > 2 * nth(right, _POSITION)),
    )


def _proved(p, goal, body):
    from logos.authoring import Fact, _Scope

    scope = _Scope(p, goal)
    scope._open()
    try:
        scope.finish(body())
    finally:
        scope.close()
    return Fact(p, goal, scope.proof)


def _panel_weight_lemmas():
    @logos.theorem
    def panel_weight_zero(value: Int, threshold: Int):
        return logos.chain(
            Lit(1) <= value, value <= _LIMIT,
            Lit(1) <= threshold, threshold <= 2 * _LIMIT,
            threshold <= 2 * value,
            _row_weight(value, threshold) == Lit(0),
        )

    @panel_weight_zero.proof
    def prove_zero(p, value, threshold):
        low = p.assume(Lit(1) <= value)
        high = p.assume(value <= _LIMIT)
        t_low = p.assume(Lit(1) <= threshold)
        t_high = p.assume(threshold <= 2 * _LIMIT)
        below = p.assume(threshold <= 2 * value)
        width = Lit(_WIDTH)
        positive = p.linear(Lit(0) < width)
        numerator = threshold - 2 * value + _WIDTH - 1
        lower = p.linear(Lit(0) * width <= numerator, using=[t_low, high])
        upper = p.linear(numerator < (Lit(0) + Lit(1)) * width, using=[below])
        return p.order("div_floor_interval", numerator, width, Lit(0),
                       using=[positive, lower, upper])

    @logos.theorem
    def panel_weight_one(value: Int, threshold: Int):
        return logos.chain(
            Lit(1) <= value, value <= _LIMIT,
            Lit(1) <= threshold, threshold <= 2 * _LIMIT,
            2 * value < threshold,
            _row_weight(value, threshold) == Lit(1),
        )

    @panel_weight_one.proof
    def prove_one(p, value, threshold):
        low = p.assume(Lit(1) <= value)
        high = p.assume(value <= _LIMIT)
        t_low = p.assume(Lit(1) <= threshold)
        t_high = p.assume(threshold <= 2 * _LIMIT)
        above = p.assume(2 * value < threshold)
        width = Lit(_WIDTH)
        positive = p.linear(Lit(0) < width)
        numerator = threshold - 2 * value + _WIDTH - 1
        successor = p.order("lt_succ_le", 2 * value, threshold, using=[above])
        lower = p.linear(Lit(1) * width <= numerator, using=[successor])
        upper = p.linear(numerator < (Lit(1) + Lit(1)) * width, using=[t_high, low])
        return p.order("div_floor_interval", numerator, width, Lit(1),
                       using=[positive, lower, upper])

    return panel_weight_zero, panel_weight_one


def _panel_lemmas():
    weight1, rank1, weight2, rank2, row2, rowsum2, colsum2, rowmajor2, colmajor2 = \
        _panel_terms()
    _, rowsum2_agrees_rank1, colsum2_agrees_row2, *_ = _panel_laws()
    zero_weight, one_weight = _panel_weight_lemmas()
    row2_interval = _interval_lemma(row2, _row_weight, 1)
    row2_zero = _interval_lemma(row2, _row_weight, 0)

    @logos.theorem
    def panel_prefix_extend(right: Seq, x: Int, j: Int):
        return logos.chain(
            Lit(0) <= j, j < length(right),
            _prefix_below(right, x, j), x > 2 * nth(right, j),
            _prefix_below(right, x, j + Lit(1)),
        )

    @panel_prefix_extend.proof
    def prove_extend(p, right, x, j):
        nonnegative = p.assume(Lit(0) <= j)
        inside_right = p.assume(j < length(right))
        old = p.assume(_prefix_below(right, x, j))
        added = p.assume(x > 2 * nth(right, j))
        with p.fix("panel_p") as fixed:
            position = fixed.variable
            bounds = p.assume((Lit(0) <= position) & (position < j + Lit(1)))
            with p.cases(p.order("lt_decidable", position, j)) as cases:
                with cases.left() as before:
                    cases.finish(p.apply(
                        old, position,
                        p.and_intro(bounds.left(), p.linear(position < j, using=[before])),
                    ))
                with cases.right() as not_before:
                    at_least = p.order("not_lt_le", position, j, using=[not_before])
                    at_most = p.order("lt_add_one_le", position, j, using=[bounds.right()])
                    same = p.order("le_antisymm", position, j, using=[at_least, at_most])
                    cases.finish(p.subst(added, p.symm(same)))
            fixed.finish(cases.result)
        return fixed.result

    @logos.theorem
    def panel_prefix_advance(left: Seq, right: Seq, cursor: Int, j: Int):
        return logos.chain(
            ordered(length(left), left),
            Lit(0) <= cursor, cursor + Lit(1) < length(left),
            Lit(0) <= j,
            _prefix_below(right, nth(left, cursor), j),
            _prefix_below(right, nth(left, cursor + Lit(1)), j),
        )

    @panel_prefix_advance.proof
    def prove_advance(p, left, right, cursor, j):
        left_order = p.assume(ordered(length(left), left))
        nonnegative = p.assume(Lit(0) <= cursor)
        in_left = p.assume(cursor + Lit(1) < length(left))
        j_nonnegative = p.assume(Lit(0) <= j)
        old = p.assume(_prefix_below(right, nth(left, cursor), j))
        pair = p.apply(
            left_order, cursor, cursor + Lit(1),
            p.and_intro(
                p.and_intro(nonnegative, p.linear(cursor < cursor + Lit(1))),
                in_left,
            ),
        )
        with p.fix("position") as fixed:
            position = fixed.variable
            inside = p.assume((Lit(0) <= position) & (position < j))
            below = p.apply(old, position, inside)
            fixed.finish(p.linear(
                2 * nth(right, position) < nth(left, cursor + Lit(1)),
                using=[below, pair],
            ))
        return fixed.result

    @logos.theorem
    def panel_position_le(right: Seq, x: Int, j: Int, position: Int):
        return logos.chain(
            Lit(0) <= j, j <= position, position < length(right),
            ordered(length(right), right),
            x <= 2 * nth(right, j),
            x <= 2 * nth(right, position),
        )

    @panel_position_le.proof
    def prove_position_le(p, right, x, j, position):
        nonnegative = p.assume(Lit(0) <= j)
        at_least_j = p.assume(j <= position)
        inside = p.assume(position < length(right))
        right_order = p.assume(ordered(length(right), right))
        bound = p.assume(x <= 2 * nth(right, j))
        with p.cases(p.order("lt_decidable", j, position)) as cases:
            with cases.left() as before:
                pair = p.apply(
                    right_order, j, position,
                    p.and_intro(p.and_intro(nonnegative, before), inside),
                )
                scaled = p.linear(2 * nth(right, j) <= 2 * nth(right, position),
                                  using=[pair])
                cases.finish(p.linear(x <= 2 * nth(right, position),
                                      using=[bound, scaled]))
            with cases.right() as not_before:
                at_most = p.order("not_lt_le", j, position, using=[not_before])
                same = p.order("le_antisymm", j, position, using=[at_least_j, at_most])
                cases.finish(p.subst(bound, same))
        return cases.result

    @logos.theorem
    def panel_row_stop(right: Seq, x: Int, j: Int):
        return logos.chain(
            Lit(0) <= j, j <= length(right),
            ordered(length(right), right),
            _values_in_domain(right),
            Lit(1) <= x, x <= _LIMIT,
            _prefix_below(right, x, j),
            ~((j < length(right)) & (x > 2 * nth(right, j))),
            row2(length(right), right, x) == j,
        )

    @panel_row_stop.proof
    def prove_stop(p, right, x, j):
        nonnegative = p.assume(Lit(0) <= j)
        in_right = p.assume(j <= length(right))
        right_order = p.assume(ordered(length(right), right))
        domain = p.assume(_values_in_domain(right))
        x_low = p.assume(Lit(1) <= x)
        x_high = p.assume(x <= _LIMIT)
        prefix = p.assume(_prefix_below(right, x, j))
        stopped = p.assume(~((j < length(right)) & (x > 2 * nth(right, j))))

        def ones():
            goal = ForallNode(
                _POSITION,
                ((Lit(0) <= _POSITION) & (_POSITION < j))
                >> (_row_weight(nth(right, _POSITION), x) == Lit(1)),
            )

            def body():
                with p.fix("panel_p") as fixed:
                    position = fixed.variable
                    inside = p.assume((Lit(0) <= position) & (position < j))
                    element = p.apply(
                        domain, position,
                        p.and_intro(
                            inside.left(),
                            p.linear(position < length(right),
                                     using=[inside.right(), in_right]),
                        ),
                    )
                    above = p.apply(prefix, position, inside)
                    fixed.finish(p.apply(
                        one_weight, nth(right, position), x,
                        element.left(), element.right(), x_low,
                        p.linear(x <= 2 * _LIMIT, using=[x_high]), above,
                    ))
                return fixed.result

            return _proved(p, goal, body)

        def zeros():
            goal = ForallNode(
                _POSITION,
                ((j <= _POSITION) & (_POSITION < length(right)))
                >> (_row_weight(nth(right, _POSITION), x) == Lit(0)),
            )

            def body():
                with p.fix("panel_p") as fixed:
                    position = fixed.variable
                    inside = p.assume((j <= position) & (position < length(right)))
                    element = p.apply(
                        domain, position,
                        p.and_intro(
                            p.linear(Lit(0) <= position,
                                     using=[nonnegative, inside.left()]),
                            inside.right(),
                        ),
                    )
                    with p.cases(p.order("lt_decidable", j, length(right))) as cases:
                        with cases.left() as live:
                            with p.negate(~(x > 2 * nth(right, j))) as no_head:
                                clash = p.not_elim(stopped, p.and_intro(live, no_head.assumption))
                                no_head.finish(clash)
                            at_most_head = p.order("not_lt_le", 2 * nth(right, j), x,
                                                   using=[no_head.result])
                            at_most_position = p.apply(
                                panel_position_le, right, x, j, position,
                                nonnegative, inside.left(), inside.right(),
                                right_order, at_most_head,
                            )
                            cases.finish(p.apply(
                                zero_weight, nth(right, position), x,
                                element.left(), element.right(), x_low,
                                p.linear(x <= 2 * _LIMIT, using=[x_high]),
                                at_most_position,
                            ))
                        with cases.right() as exhausted:
                            at_least = p.order("not_lt_le", j, length(right),
                                               using=[exhausted])
                            same = p.order("le_antisymm", j, length(right),
                                           using=[in_right, at_least])
                            impossible = p.linear(False, using=[inside.left(), inside.right(), same])
                            cases.finish(p.ex_falso(impossible))
                    fixed.finish(cases.result)
                return fixed.result

            return _proved(p, goal, body)

        ones_fact = ones()
        zeros_fact = zeros()
        zero = p.order("le_refl", Lit(0))
        j_nonnegative = _not_negative(p, nonnegative, j)
        head_count = p.apply(row2_interval, right, x, Lit(0), j,
                             zero, j_nonnegative, ones_fact)
        tail_bound = _not_less(p, length(right), j, in_right)
        length_nonnegative = p.order("length_nonneg", right)
        tail = p.apply(row2_zero, right, x, j, length(right),
                       nonnegative, tail_bound, zeros_fact)
        head_value = _linear_equality(
            p, row2(j, right, x) == j, head_count,
            p.recursor_base(row2, right, x),
        )
        tail_value = _linear_equality(
            p, row2(length(right), right, x) == j, tail, head_value,
        )
        return tail_value

    @logos.theorem
    def panel_outer_step(left: Seq, right: Seq, cursor: Int, j: Int,
                         count: Int, before: Int, after: Int):
        return logos.chain(
            Lit(0) <= cursor, cursor < length(left),
            count == before + after + colmajor2(cursor, left, right, length(right)),
            j == row2(length(right), right, nth(left, cursor)),
            count + j
            == before + after + colmajor2(cursor + Lit(1), left, right, length(right)),
        )

    @panel_outer_step.proof
    def prove_outer(p, left, right, cursor, j, count, before, after):
        nonnegative = p.assume(Lit(0) <= cursor)
        inside = p.assume(cursor < length(left))
        current = p.assume(
            count == before + after + colmajor2(cursor, left, right, length(right))
        )
        counted = p.assume(j == row2(length(right), right, nth(left, cursor)))
        step = p.recursor_step(colmajor2, cursor,
                               _not_negative(p, nonnegative, cursor),
                               left, right, length(right))
        column = p.apply(colsum2_agrees_row2, left, right, cursor, length(right),
                         p.order("length_nonneg", right))
        return _linear_equality(p, p.goal, step, column, current, counted)

    return (panel_prefix_extend, panel_prefix_advance, panel_position_le,
            panel_row_stop, panel_outer_step)


_PANEL_CACHE = None


def _panel_count_lemmas():
    global _PANEL_CACHE
    if _PANEL_CACHE is None:
        _PANEL_CACHE = _panel_lemmas()
    return _PANEL_CACHE
