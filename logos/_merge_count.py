"""Checked count lemmas for the savings merge loop.

The loop counter adds ``len(left) - i`` when it takes ``right[j]``.  That block
is the number of left elements above ``right[j]``, which is a row of the
two-sequence rectangle.  These lemmas prove the block, the empty tail after the
left input is exhausted, and the exit identity, so the loop's counter can be
tied to the rectangle the transport lemmas already move.
"""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos._merge_contract import ordered
from logos._pair_contract import _PRICE_LIMIT, _values_in_domain
from logos._prefix_fold import _constant_interval, _interval_lemma, _linear_equality
from logos._rectangle_transport import _rectangle_folds, _rectangle_laws
from logos.expr import ForallNode, Le, Lit, Not, Var
from logos.sequence import length, nth

_WIDTH = 2_000_000_000
_LIMIT = _PRICE_LIMIT
_POSITION = Var("position", int)


def _weight(value, threshold):
    return (value - threshold + _WIDTH - 1) // _WIDTH


def _proved_forall(p, goal, body):
    """Prove a quantified fact in its own scope and return it as a fact."""
    from logos.authoring import Fact, _Scope

    scope = _Scope(p, goal)
    scope._open()
    try:
        scope.finish(body())
    finally:
        scope.close()
    return Fact(p, goal, scope.proof)


def _not_negative(p, lower, variable):
    with p.negate(~(variable < 0)) as natural:
        natural.finish(p.linear(False, using=[natural.assumption, lower]))
    return natural.result


def _weight_lemmas():
    @logos.theorem
    def weight_zero(x: Int, q: Int):
        return logos.chain(
            1 <= x, x <= _LIMIT, 1 <= q, q <= _LIMIT, x <= q,
            _weight(x, q) == Lit(0),
        )

    @weight_zero.proof
    def prove_zero(p, x, q):
        x_low = p.assume(1 <= x)
        x_high = p.assume(x <= _LIMIT)
        q_low = p.assume(1 <= q)
        q_high = p.assume(q <= _LIMIT)
        below = p.assume(x <= q)
        width = Lit(_WIDTH)
        zero_width = p.linear(Lit(0) < width)
        numerator = x - q + _WIDTH - 1
        lower = p.linear(Lit(0) * width <= numerator, using=[x_low, q_high])
        upper = p.linear(numerator < (Lit(0) + Lit(1)) * width, using=[below])
        return p.order("div_floor_interval", numerator, width, Lit(0),
                       using=[zero_width, lower, upper])

    @logos.theorem
    def weight_one(x: Int, q: Int):
        return logos.chain(
            1 <= x, x <= _LIMIT, 1 <= q, q <= _LIMIT, q < x,
            _weight(x, q) == Lit(1),
        )

    @weight_one.proof
    def prove_one(p, x, q):
        x_low = p.assume(1 <= x)
        x_high = p.assume(x <= _LIMIT)
        q_low = p.assume(1 <= q)
        q_high = p.assume(q <= _LIMIT)
        above = p.assume(q < x)
        width = Lit(_WIDTH)
        zero_width = p.linear(Lit(0) < width)
        numerator = x - q + _WIDTH - 1
        successor = p.order("lt_succ_le", q, x, using=[above])
        lower = p.linear(Lit(1) * width <= numerator, using=[successor])
        upper = p.linear(numerator < (Lit(1) + Lit(1)) * width, using=[x_high, q_low])
        return p.order("div_floor_interval", numerator, width, Lit(1),
                       using=[zero_width, lower, upper])

    return weight_zero, weight_one


def _not_negative(p, lower, variable):
    with p.negate(~(variable < Lit(0))) as natural:
        natural.finish(p.linear(False, using=[natural.assumption, lower]))
    return natural.result


def _not_less(p, upper, lower, lower_at_most):
    """``~(upper < lower)`` from ``lower <= upper``."""
    with p.negate(~(upper < lower)) as strict:
        strict.finish(p.linear(False, using=[strict.assumption, lower_at_most]))
    return strict.result


def _contributions(xs, threshold, start, stop, bit):
    return ForallNode(
        _POSITION,
        ((start <= _POSITION) & (_POSITION < stop))
        >> (_weight(nth(xs, _POSITION), threshold) == Lit(bit)),
    )


def _count_from_cut(weight_zero, weight_one, zero_interval, one_interval):
    """``rowsum`` of the full left input, cut at the cursor ``i``."""
    _, rank, _, rowsum, _, _, _ = _rectangle_folds()
    _, _, rowsum_agrees_rank, *_ = _rectangle_laws()

    @logos.theorem
    def cross_row_count(left: Seq, right: Seq, i: Int, j: Int):
        ordered_left = ordered(length(left), left)
        earlier = _earlier(left, right, i, j)
        return logos.chain(
            Lit(0) <= i, i <= length(left), i < length(left),
            Lit(0) <= j, j < length(right),
            ordered_left, _values_in_domain(left), _values_in_domain(right),
            earlier, nth(right, j) < nth(left, i),
            rowsum(length(left), left, right, j) == length(left) - i,
        )

    @cross_row_count.proof
    def prove_cut(p, left, right, i, j):
        i_nonnegative = p.assume(Lit(0) <= i)
        i_in_left = p.assume(i <= length(left))
        i_below = p.assume(i < length(left))
        j_nonnegative = p.assume(Lit(0) <= j)
        j_in_right = p.assume(j < length(right))
        left_order = p.assume(ordered(length(left), left))
        left_domain = p.assume(_values_in_domain(left))
        right_domain = p.assume(_values_in_domain(right))
        earlier = p.assume(_earlier(left, right, i, j))
        head_above = p.assume(nth(right, j) < nth(left, i))
        threshold = nth(right, j)
        threshold_bounds = p.apply(right_domain, j, p.and_intro(j_nonnegative, j_in_right))
        threshold_low = threshold_bounds.left()
        threshold_high = threshold_bounds.right()

        def element_bounds(position, lower, upper):
            bounds = p.apply(left_domain, position, p.and_intro(lower, upper))
            return bounds.left(), bounds.right()

        def zero_contributions():
            goal = _contributions(left, threshold, Lit(0), i, 0)
            with p.fix("position") as fixed:
                position = fixed.variable
                inside = p.assume((Lit(0) <= position) & (position < i))
                low, high = element_bounds(
                    position, inside.left(),
                    p.linear(position < length(left), using=[inside.right(), i_in_left]),
                )
                at_most = p.apply(earlier, position, inside)
                fixed.finish(p.apply(
                    weight_zero, nth(left, position), threshold,
                    low, high, threshold_low, threshold_high, at_most,
                ))
            return fixed.result

        def one_contributions():
            goal = _contributions(left, threshold, i, length(left), 1)
            with p.fix("position") as fixed:
                position = fixed.variable
                inside = p.assume((i <= position) & (position < length(left)))
                low, high = element_bounds(
                    position, p.linear(Lit(0) <= position, using=[i_nonnegative, inside.left()]),
                    inside.right(),
                )
                with p.cases(p.order("lt_decidable", i, position)) as cases:
                    with cases.left() as after_head:
                        ordered_pair = p.apply(
                            left_order, i, position,
                            p.and_intro(
                                p.and_intro(i_nonnegative, after_head),
                                p.linear(position < length(left), using=[inside.right()]),
                            ),
                        )
                        above = p.linear(threshold < nth(left, position), using=[head_above, ordered_pair])
                        cases.finish(p.apply(
                            weight_one, nth(left, position), threshold,
                            low, high, threshold_low, threshold_high, above,
                        ))
                    with cases.right() as not_after:
                        position_at_most = p.order("not_lt_le", i, position, using=[not_after])
                        same = p.order("le_antisymm", i, position,
                                       using=[p.linear(i <= position, using=[inside.left()]),
                                              position_at_most])
                        rewritten = p.subst(head_above, same)
                        cases.finish(p.apply(
                            weight_one, nth(left, position), threshold,
                            low, high, threshold_low, threshold_high, rewritten,
                        ))
                fixed.finish(cases.result)
            return fixed.result

        first = _proved_forall(p, _contributions(left, threshold, Lit(0), i, 0), zero_contributions)
        second = _proved_forall(p, _contributions(left, threshold, i, length(left), 1), one_contributions)
        zero = p.order("le_refl", Lit(0))
        head_not_negative = _not_negative(p, i_nonnegative, i)
        length_not_below = _not_less(p, length(left), i, i_in_left)
        prefix_count = p.apply(zero_interval, left, threshold, Lit(0), i, zero, head_not_negative, first)
        suffix_count = p.apply(one_interval, left, threshold, i, length(left),
                               i_nonnegative, length_not_below, second)
        base = p.recursor_base(rank, left, threshold)
        bridge = p.apply(rowsum_agrees_rank, left, right, length(left), j,
                         p.order("length_nonneg", left))
        return _linear_equality(
            p, p.goal, bridge, prefix_count, suffix_count, base,
        )

    return cross_row_count


def _zero_row_left(left, right, j):
    p_position = Var("zero_p", int)
    return ForallNode(
        p_position,
        ((Lit(0) <= p_position) & (p_position < length(left)))
        >> (nth(left, p_position) <= nth(right, j)),
    )


def _exhausted_row(weight_zero, zero_interval):
    """When every left element is at most the right head, the row is zero."""
    _, rank, _, rowsum, _, _, _ = _rectangle_folds()
    _, _, rowsum_agrees_rank, *_ = _rectangle_laws()

    @logos.theorem
    def cross_row_zero(left: Seq, right: Seq, j: Int):
        return logos.chain(
            Lit(0) <= j, j < length(right),
            _values_in_domain(left), _values_in_domain(right),
            _zero_row_left(left, right, j),
            rowsum(length(left), left, right, j) == Lit(0),
        )

    @cross_row_zero.proof
    def prove_zero_row(p, left, right, j):
        j_nonnegative = p.assume(Lit(0) <= j)
        j_in_right = p.assume(j < length(right))
        left_domain = p.assume(_values_in_domain(left))
        right_domain = p.assume(_values_in_domain(right))
        exhausted = p.assume(_zero_row_left(left, right, j))
        threshold = nth(right, j)
        threshold_bounds = p.apply(right_domain, j, p.and_intro(j_nonnegative, j_in_right))
        threshold_low = threshold_bounds.left()
        threshold_high = threshold_bounds.right()
        position = Var("zero_p", int)

        def contributions():
            goal = _contributions(left, threshold, Lit(0), length(left), 0)
            with p.fix("position") as fixed:
                fixed_position = fixed.variable
                inside = p.assume((Lit(0) <= fixed_position) & (fixed_position < length(left)))
                element = p.apply(left_domain, fixed_position, inside)
                at_most = p.apply(exhausted, fixed_position, inside)
                fixed.finish(p.apply(
                    weight_zero, nth(left, fixed_position), threshold,
                    element.left(), element.right(), threshold_low, threshold_high, at_most,
                ))
            return fixed.result

        zeros = _proved_forall(p, _contributions(left, threshold, Lit(0), length(left), 0), contributions)
        zero = p.order("le_refl", Lit(0))
        length_nonnegative = p.order("length_nonneg", left)
        length_not_negative = _not_negative(p, length_nonnegative, length(left))
        counted = p.apply(zero_interval, left, threshold, Lit(0), length(left),
                          zero, length_not_negative, zeros)
        base = p.recursor_base(rank, left, threshold)
        bridge = p.apply(rowsum_agrees_rank, left, right, length(left), j, length_nonnegative)
        return _linear_equality(p, p.goal, bridge, counted, base)

    return cross_row_zero


def _tail_rows(left, right, j, count):
    tail = Var("tail_q", int)
    rowsum = _rectangle_folds()[3]
    return ForallNode(
        tail,
        ((j <= tail) & (tail < j + count))
        >> (rowsum(length(left), left, right, tail) == Lit(0)),
    )


def _tail_zero_lemma(group):
    """A zero tail after the cursor does not change the row-major sum."""
    weight, rank, _, rowsum, _, rowmajor, colmajor = _rectangle_folds()

    def zero_tail(left, right, j, count):
        return _tail_rows(left, right, j, count)

    @logos.theorem
    def rowmajor_tail_zero(left: Seq, right: Seq, j: Int, count: Int):
        return logos.chain(
            Lit(0) <= j, Lit(0) <= count, j + count <= length(right),
            zero_tail(left, right, j, count),
            rowmajor(j + count, left, right, length(left))
            == rowmajor(j, left, right, length(left)),
        )

    @rowmajor_tail_zero.proof
    def prove_tail(p, left, right, j, count):
        from logos.authoring import Fact
        from logos.kernel import ForallElim, ForallIntro, HypRef, ImpliesElim, ImpliesIntro

        j_nonnegative = p.assume(Lit(0) <= j)
        count_nonnegative = p.assume(Lit(0) <= count)
        size = length(left)
        with p.induction(count, 0, nonnegative=_not_negative(p, count_nonnegative, count)) as induction:
            with induction.base() as base:
                p.assume(j + Lit(0) <= length(right))
                p.assume(zero_tail(left, right, j, Lit(0)))
                aligned = _linear_equality(p, j + Lit(0) == j)
                reflexive = p.refl(rowmajor(j, left, right, size))
                base.finish(p.subst(reflexive, p.symm(aligned)))
            with induction.step() as step:
                k = step.variable
                successor = p.assume(j + (k + Lit(1)) <= length(right))
                zeros = p.assume(zero_tail(left, right, j, k + Lit(1)))
                previous_bound = p.linear(j + k <= length(right), using=[successor])
                k_nonnegative = p.order("not_lt_le", k, 0, using=[step.nonnegative])
                position = Var("restricted_q", int)
                premise = (j <= position) & (position < j + k)
                premise_name = p._fresh("tail_bounds")
                tail_bounds = Fact(p, premise, HypRef(premise_name))
                inside_successor = p.linear(position < j + (k + Lit(1)),
                                            using=[tail_bounds.right()])
                bounds = p.and_intro(tail_bounds.left(), inside_successor)
                old_zero = ImpliesElim(ForallElim(zeros.proof, position), bounds.proof)
                restricted = Fact(
                    p, zero_tail(left, right, j, k),
                    ForallIntro(position, ImpliesIntro(premise, premise_name, old_zero)),
                )
                hypothesis = p.apply(step.hypothesis, previous_bound, restricted)
                argument_nonnegative = p.linear(Lit(0) <= j + k,
                                                using=[j_nonnegative, k_nonnegative])
                natural = _not_negative(p, argument_nonnegative, j + k)
                equation = p.recursor_step(rowmajor, j + k, natural, left, right, size)
                row_zero = p.apply(
                    zeros, j + k,
                    p.and_intro(
                        p.linear(j <= j + k, using=[k_nonnegative]),
                        p.linear(j + k < j + (k + Lit(1)), using=[k_nonnegative]),
                    ),
                )
                aligned = _linear_equality(p, (j + k) + Lit(1) == j + (k + Lit(1)))
                equation = p.subst(equation, aligned)
                step.finish(_linear_equality(p, p.goal, equation, row_zero, hypothesis))
        return induction.result

    return rowmajor_tail_zero


def _exit_count(tail_zero, cross_row_zero):
    """The exit identity: the loop counter is the full rectangle."""
    weight, rank, _, rowsum, _, rowmajor, colmajor = _rectangle_folds()
    _, _, _, _, _, _, rectangle_fubini, _, _, _ = _rectangle_laws()
    @logos.theorem
    def merge_exit_count(left: Seq, right: Seq, i: Int, j: Int, across: Int):
        return logos.chain(
            across == rowmajor(j, left, right, length(left)),
            Not((i < length(left)) & (j < length(right))),
            Lit(0) <= i, i <= length(left),
            Lit(0) <= j, j <= length(right),
            ordered(length(left), left),
            ordered(length(right), right),
            _values_in_domain(left), _values_in_domain(right),
            _guarded_lower(left, right, i, j),
            across == colmajor(length(left), left, right, length(right)),
        )

    @merge_exit_count.proof
    def prove_exit(p, left, right, i, j, across):
        from logos.authoring import Fact
        from logos.kernel import ForallElim, ForallIntro, HypRef, ImpliesElim, ImpliesIntro

        current = p.assume(across == rowmajor(j, left, right, length(left)))
        stopped = p.assume(Not((i < length(left)) & (j < length(right))))
        i_nonnegative = p.assume(Lit(0) <= i)
        i_in_left = p.assume(i <= length(left))
        j_nonnegative = p.assume(Lit(0) <= j)
        j_in_right = p.assume(j <= length(right))
        left_order = p.assume(ordered(length(left), left))
        right_order = p.assume(ordered(length(right), right))
        left_domain = p.assume(_values_in_domain(left))
        right_domain = p.assume(_values_in_domain(right))
        lower = p.assume(_guarded_lower(left, right, i, j))
        size_left = length(left)
        size_right = length(right)

        def fubini():
            return p.apply(
                rectangle_fubini, left, right, size_left, size_right,
                p.order("length_nonneg", left), p.order("length_nonneg", right),
            )

        with p.cases(p.order("lt_decidable", j, size_right)) as cases:
            with cases.left() as inside_right:
                right_now = p.apply(lower, inside_right)
                left_exhausted = _not_lt_le_from(p, stopped, inside_right, i, size_left)
                same_i = p.order("le_antisymm", i, size_left, using=[left_exhausted, i_in_left])
                count = size_right - j

                def zero_rows():
                    goal = _tail_rows(left, right, j, count)
                    with p.fix("position") as fixed:
                        position = fixed.variable
                        inside = p.assume((j <= position) & (position < j + count))
                        position_in_right = p.linear(position < size_right, using=[inside.right()])
                        lower_fact = p.apply(lower, inside_right)

                        def below_row():
                            row_goal = _zero_row_left(left, right, position)
                            with p.fix("row_position") as row_fixed:
                                row_position = row_fixed.variable
                                row_inside = p.assume(
                                    (Lit(0) <= row_position) & (row_position < size_left)
                                )
                                with p.cases(p.order("lt_decidable", j, position)) as order_cases:
                                    with order_cases.left() as before:
                                        ordered_pair = p.apply(
                                            right_order, j, position,
                                            p.and_intro(
                                                p.and_intro(j_nonnegative, before),
                                                position_in_right,
                                            ),
                                        )
                                        below_i = p.subst(row_inside.right(), p.symm(same_i))
                                        lowered = p.apply(
                                            lower_fact, row_position,
                                            p.and_intro(row_inside.left(), below_i),
                                        )
                                        order_cases.finish(p.linear(
                                            nth(left, row_position) <= nth(right, position),
                                            using=[lowered, ordered_pair],
                                        ))
                                    with order_cases.right() as not_before:
                                        at_most = p.order("not_lt_le", j, position, using=[not_before])
                                        same = p.order("le_antisymm", j, position,
                                                       using=[inside.left(), at_most])
                                        shifted = p.symm(p.subst(p.refl(nth(right, j)), same))
                                        aligned = p.linear(
                                            nth(right, j) <= nth(right, position), using=[shifted],
                                        )
                                        order_cases.finish(p.order(
                                            "le_trans", nth(left, row_position), nth(right, j),
                                            nth(right, position), using=[lowered, aligned],
                                        ))
                                row_fixed.finish(order_cases.result)
                            return row_fixed.result

                        row_below = _proved_forall(p, _zero_row_left(left, right, position), below_row)
                        fixed.finish(p.apply(
                            cross_row_zero, left, right, position,
                            p.linear(Lit(0) <= position, using=[j_nonnegative, inside.left()]),
                            position_in_right, left_domain, right_domain, row_below,
                        ))
                    return fixed.result

                rows = _proved_forall(p, _tail_rows(left, right, j, count), zero_rows)
                tail = p.apply(
                    tail_zero, left, right, j, count,
                    j_nonnegative, p.linear(Lit(0) <= count, using=[inside_right, j_in_right]),
                    p.linear(j + count <= size_right, using=[j_in_right]), rows,
                )
                aligned = _linear_equality(p, j + count == size_right)
                tail = p.subst(tail, aligned)
                cases.finish(p.trans(
                    p.trans(current, p.symm(tail)), fubini(),
                ))
            with cases.right() as outside_right:
                at_least = p.order("not_lt_le", j, size_right, using=[outside_right])
                same_j = p.order("le_antisymm", j, size_right, using=[at_least, j_in_right])
                rewritten = p.subst(current, same_j)
                cases.finish(p.trans(rewritten, fubini()))
        return cases.result

    return merge_exit_count


def _not_lt_le_from(p, stopped, inside_right, i, size_left):
    """``len(left) <= i`` at exit when the right input is still live."""
    goal = Le(size_left, i)

    def body():
        with p.cases(p.order("lt_decidable", i, size_left)) as cases:
            with cases.left() as active:
                clash = p.not_elim(stopped, p.and_intro(active, inside_right))
                cases.finish(p.ex_falso(clash))
            with cases.right() as finished:
                cases.finish(p.order("not_lt_le", i, size_left, using=[finished]))
        return cases.result

    return _proved_forall(p, goal, body)


def _guarded_lower(left, right, i, j):
    p_position = Var("lower_p", int)
    return (j < length(right)) >> ForallNode(
        p_position,
        ((Lit(0) <= p_position) & (p_position < i)) >> (nth(left, p_position) <= nth(right, j)),
    )


def _earlier(left, right, i, j):
    p_position = Var("lower_p", int)
    return ForallNode(
        p_position,
        ((Lit(0) <= p_position) & (p_position < i))
        >> (nth(left, p_position) <= nth(right, j)),
    )


def _not_le_lt():
    """A failed ``a <= b`` in the total order gives ``b < a``."""

    @logos.theorem
    def not_le_lt(a: Int, b: Int):
        return logos.chain(~(a <= b), b < a)

    @not_le_lt.proof
    def prove_not_le_lt(p, a, b):
        not_le = p.assume(~(a <= b))
        at_least = p.order("le_total", a, b)
        with p.cases(at_least) as cases:
            with cases.left() as below:
                cases.finish(p.ex_falso(p.not_elim(not_le, below)))
            with cases.right() as above:
                with p.contradict(b < a) as strict:
                    with p.cases(p.order("lt_trichotomy", a, b)) as order_cases:
                        with order_cases.left() as a_below:
                            ordered = p.order("lt_to_le", a, b, using=[a_below])
                            order_cases.finish(p.ex_falso(p.not_elim(not_le, ordered)))
                        with order_cases.right() as rest:
                            with p.cases(rest) as alternatives:
                                with alternatives.left() as same:
                                    reflexive = p.order("le_refl", b)
                                    rewritten = p.subst(reflexive, p.symm(same))
                                    alternatives.finish(p.ex_falso(p.not_elim(not_le, rewritten)))
                                with alternatives.right() as b_below:
                                    alternatives.finish(p.ex_falso(
                                        p.not_elim(strict.assumption, b_below)))
                            order_cases.finish(alternatives.result)
                    strict.finish(order_cases.result)
                cases.finish(strict.result)
        return cases.result

    return not_le_lt


def _count_step(cross_row_count, order):
    """One take-right step of the loop counter, tied to the rectangle row."""
    _, rank, _, rowsum, _, rowmajor, colmajor = _rectangle_folds()

    @logos.theorem
    def merge_count_step(left: Seq, right: Seq, i: Int, j: Int, across: Int):
        return logos.chain(
            Lit(0) <= i, i < length(left),
            Lit(0) <= j, j < length(right),
            ordered(length(left), left),
            _values_in_domain(left), _values_in_domain(right),
            _earlier(left, right, i, j),
            ~(nth(left, i) <= nth(right, j)),
            across == rowmajor(j, left, right, length(left)),
            across + (length(left) - i) == rowmajor(j + 1, left, right, length(left)),
        )

    @merge_count_step.proof
    def prove_step(p, left, right, i, j, across):
        i_nonnegative = p.assume(Lit(0) <= i)
        i_below = p.assume(i < length(left))
        j_nonnegative = p.assume(Lit(0) <= j)
        j_below = p.assume(j < length(right))
        left_order = p.assume(ordered(length(left), left))
        left_domain = p.assume(_values_in_domain(left))
        right_domain = p.assume(_values_in_domain(right))
        earlier = p.assume(_earlier(left, right, i, j))
        not_le = p.assume(~(nth(left, i) <= nth(right, j)))
        current = p.assume(across == rowmajor(j, left, right, length(left)))
        head_above = p.apply(order, nth(left, i), nth(right, j), not_le)
        j_nonnegative_ord = p.order("not_lt_le", j, 0, using=[
            _not_negative(p, j_nonnegative, j)
        ])
        step = p.recursor_step(rowmajor, j, _not_negative(p, j_nonnegative, j),
                               left, right, length(left))
        count = p.apply(
            cross_row_count, left, right, i, j,
            i_nonnegative, p.linear(i <= length(left), using=[i_below]), i_below,
            j_nonnegative, j_below, left_order, left_domain, right_domain,
            earlier, head_above,
        )
        return _linear_equality(p, p.goal, step, count, current)

    return merge_count_step


def _merge_count_lemmas():
    """The checked count lemmas, built once per process."""
    global _COUNT_CACHE
    if _COUNT_CACHE is None:
        zero, one = _weight_lemmas()
        _, rank, _, _, _, _, _ = _rectangle_folds()
        zero_interval = _interval_lemma(rank, _weight, 0)
        one_interval = _interval_lemma(rank, _weight, 1)
        cutoff = _count_from_cut(zero, one, zero_interval, one_interval)
        exhausted = _exhausted_row(zero, zero_interval)
        tail = _tail_zero_lemma(None)
        order = _not_le_lt()
        _COUNT_CACHE = (zero, one, cutoff, exhausted, tail,
                        _exit_count(tail, exhausted),
                        _count_step(cutoff, order))
    return _COUNT_CACHE


_COUNT_CACHE = None
