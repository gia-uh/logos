"""Facts about replacing a single entry in a finite numbering sequence."""

import logos
from logos import Int, Seq, chain, exists, forall, length, lit, nth
from logos.domains.graph_theory import _last_index, _linear_eq, _read_last, _read_old, _rewrite
from logos.sequence import _concat, _empty, _singleton, _slice


def _replace_entry(xs, i, value):
    return _concat(_slice(xs, 0, i), _concat(_singleton(value), _slice(xs, i + 1, length(xs))))


def _slice_length(p, xs, start, end, lower, ordered, upper):
    return p.order("seq_slice_len", xs, start, end,
                   using=[p.and_intro(p.and_intro(lower, ordered), upper)])


@logos.theorem
def _numbering_update_keeps_length(xs: Seq, i: Int, value: Int):
    return chain(lit(0) <= i, i < length(xs),
                 length(_replace_entry(xs, i, value)) == length(xs))


@_numbering_update_keeps_length.proof
def _prove_update_length(p, xs, i, value):
    lower = p.assume(lit(0) <= i)
    upper = p.assume(i < length(xs))
    size = length(xs)
    prefix = _slice(xs, 0, i)
    one = _singleton(value)
    suffix = _slice(xs, i + 1, size)
    prefix_len = _slice_length(p, xs, lit(0), i, p.linear(lit(0) <= 0), lower,
                               p.linear(i <= size, using=[upper]))
    suffix_within = p.order("lt_succ_le", i, size, using=[upper])
    suffix_len = _slice_length(p, xs, i + 1, size, p.linear(lit(0) <= i + 1, using=[lower]),
                               suffix_within, p.order("le_refl", size))
    one_len = p.order("seq_singleton_len", value)
    lengths = p.order("seq_concat_len", prefix, _concat(one, suffix))
    tail = p.order("seq_concat_len", one, suffix)
    expanded = p.subst(p.subst(p.subst(p.subst(lengths, tail), prefix_len), one_len), suffix_len)
    simplified = _linear_eq(p, (i - 0) + (lit(1) + (size - (i + 1))), size)
    return p.trans(expanded, simplified)


@logos.theorem
def _numbering_update_reads_new_value(xs: Seq, i: Int, value: Int):
    return chain(lit(0) <= i, i < length(xs), nth(_replace_entry(xs, i, value), i) == value)


@_numbering_update_reads_new_value.proof
def _prove_update_lookup(p, xs, i, value):
    lower = p.assume(lit(0) <= i)
    upper = p.assume(i < length(xs))
    zero = lit(0)
    prefix = _slice(xs, zero, i)
    one = _singleton(value)
    suffix = _slice(xs, i + 1, length(xs))
    tail = _concat(one, suffix)
    prefix_len = _slice_length(p, xs, zero, i, p.linear(zero <= 0), lower,
                               p.linear(i <= length(xs), using=[upper]))
    one_len = p.order("seq_singleton_len", value)
    tail_len = p.order("seq_concat_len", one, suffix)
    suffix_len = p.order("length_nonneg", suffix)
    zero_le_zero = p.linear(zero <= 0)
    zero_in_tail = p.linear(zero < length(tail), using=[tail_len, one_len, suffix_len])
    zero_in_one = p.linear(zero < length(one), using=[one_len])
    written = p.order("seq_concat_right_at", prefix, tail, zero,
                      using=[p.and_intro(zero_le_zero, zero_in_tail)])
    shifted = _linear_eq(p, length(prefix) + zero, i, prefix_len)
    at_tail = _rewrite(p, shifted, written,
                       lambda k: nth(_replace_entry(xs, i, value), k) == nth(tail, 0))
    at_one = p.order("seq_concat_left_at", one, suffix, zero,
                     using=[p.and_intro(zero_le_zero, zero_in_one)])
    return p.trans(p.trans(at_tail, at_one), p.order("seq_singleton_at", value))


def _slice_read(p, xs, lo, hi, j, lower, ordered, upper, nonnegative, inside):
    return p.order("seq_slice_at", xs, lo, hi, j, using=[
        p.and_intro(p.and_intro(lower, ordered), upper),
        p.and_intro(nonnegative, inside),
    ])


@logos.theorem
def _numbering_update_reads_other_value(xs: Seq, i: Int, value: Int, j: Int):
    return chain(lit(0) <= i, i < length(xs), lit(0) <= j, j < length(xs), ~(i == j),
                 nth(_replace_entry(xs, i, value), j) == nth(xs, j))


@_numbering_update_reads_other_value.proof
def _prove_update_other_lookup(p, xs, i, value, j):
    i_nonnegative = p.assume(lit(0) <= i)
    i_inside = p.assume(i < length(xs))
    j_nonnegative = p.assume(lit(0) <= j)
    j_inside = p.assume(j < length(xs))
    different = p.assume(~(i == j))
    size = length(xs)
    zero = lit(0)
    prefix = _slice(xs, zero, i)
    one = _singleton(value)
    suffix = _slice(xs, i + 1, size)
    tail = _concat(one, suffix)
    zero_nonnegative = p.linear(zero <= 0)
    i_within = p.linear(i <= size, using=[i_inside])
    prefix_len = _slice_length(p, xs, zero, i, zero_nonnegative, i_nonnegative, i_within)
    with p.cases(p.order("lt_decidable", j, i)) as cases:
        with cases.left() as before:
            j_in_prefix = p.linear(j < length(prefix), using=[before, prefix_len])
            read = p.order("seq_concat_left_at", prefix, tail, j,
                           using=[p.and_intro(j_nonnegative, j_in_prefix)])
            estimate = p.linear(j < i - zero, using=[before])
            old = _slice_read(p, xs, zero, i, j, zero_nonnegative, i_nonnegative, i_within,
                              j_nonnegative, estimate)
            same_index = _linear_eq(p, zero + j, j)
            old = _rewrite(p, same_index, old, lambda k: nth(prefix, j) == nth(xs, k))
            cases.finish(p.trans(read, old))
        with cases.right() as not_before:
            i_le_j = p.order("not_lt_le", j, i, using=[not_before])
            with p.contradict(i < j) as after:
                j_le_i = p.order("not_lt_le", i, j, using=[after.assumption])
                same = p.order("le_antisymm", i, j, using=[i_le_j, j_le_i])
                after.finish(p.not_elim(different, same))
            cut = i + 1
            after_cut = p.order("lt_succ_le", i, j, using=[after.result])
            cut_nonnegative = p.linear(zero <= cut, using=[i_nonnegative])
            cut_within = p.order("lt_succ_le", i, size, using=[i_inside])
            size_refl = p.order("le_refl", size)
            suffix_len = _slice_length(p, xs, cut, size, cut_nonnegative, cut_within, size_refl)
            one_len = p.order("seq_singleton_len", value)
            tail_len = p.order("seq_concat_len", one, suffix)
            offset = j - cut
            offset_nonnegative = p.linear(zero <= offset, using=[after_cut])
            offset_inside = p.linear(offset < size - cut, using=[j_inside])
            offset_in_suffix = p.linear(offset < length(suffix), using=[offset_inside, suffix_len])
            shifted = length(one) + offset
            shift_nonnegative = p.linear(zero <= shifted, using=[one_len, offset_nonnegative])
            shift_in_tail = p.linear(shifted < length(tail), using=[tail_len, offset_in_suffix])
            read = p.order("seq_concat_right_at", prefix, tail, shifted,
                           using=[p.and_intro(shift_nonnegative, shift_in_tail)])
            from_tail = p.order("seq_concat_right_at", one, suffix, offset,
                                using=[p.and_intro(offset_nonnegative, offset_in_suffix)])
            old = _slice_read(p, xs, cut, size, offset, cut_nonnegative, cut_within, size_refl,
                              offset_nonnegative, offset_inside)
            address = _linear_eq(p, length(prefix) + shifted, j, prefix_len, one_len)
            original_index = _linear_eq(p, cut + offset, j)
            read = _rewrite(p, address, read,
                            lambda k: nth(_replace_entry(xs, i, value), k) == nth(tail, shifted))
            old = _rewrite(p, original_index, old,
                           lambda k: nth(suffix, offset) == nth(xs, k))
            cases.finish(p.trans(p.trans(read, from_tail), old))
    return cases.result


def _constant_entries(xs, size, value):
    return forall(Int, lambda j: chain(lit(0) <= j, j < size, nth(xs, j) == value))


@logos.theorem
def _empty_entries(value: Int, j: Int):
    return chain(lit(0) <= j, j < 0, nth(_empty(), j) == value)


@_empty_entries.proof
def _prove_empty_entries(p, value, j):
    lower = p.assume(lit(0) <= j)
    upper = p.assume(j < 0)
    return p.ex_falso(p.linear(False, using=[lower, upper]))


@logos.theorem
def _append_constant(xs: Seq, value: Int):
    size = length(xs)
    return _constant_entries(xs, size, value) >> _constant_entries(
        _concat(xs, _singleton(value)), size + 1, value)


@_append_constant.proof
def _prove_append_constant(p, xs, value):
    size = length(xs)
    constant = p.assume(_constant_entries(xs, size, value))
    with p.fix("j") as fixed:
        j = fixed.variable
        lower = p.assume(lit(0) <= j)
        upper = p.assume(j < size + 1)
        with p.cases(p.order("lt_decidable", j, size)) as cases:
            with cases.left() as before:
                old = p.apply(constant, j, lower, before)
                cases.finish(p.trans(_read_old(p, xs, value, j, lower, before), old))
            with cases.right() as not_before:
                last = _last_index(p, j, size, not_before, upper)
                cases.finish(_rewrite(p, p.symm(last), _read_last(p, xs, value),
                                      lambda k: nth(_concat(xs, _singleton(value)), k) == value))
        fixed.finish(cases.result)
    return fixed.result


@logos.theorem
def _constant_sequence(size: Int, value: Int):
    return ~(size < 0) >> exists(Seq, lambda xs:
                                (length(xs) == size) & _constant_entries(xs, size, value))


@_constant_sequence.proof
def _prove_constant_sequence(p, size, value):
    nonnegative = p.assume(~(size < 0))
    with p.induction(size, nonnegative=nonnegative) as induction:
        with induction.base() as base:
            base.finish(p.witness(_empty(), p.and_intro(p.order("seq_empty_len"),
                                                        p.apply(_empty_entries, value))))
        with induction.step() as step:
            k = step.variable
            xs, old = p.obtain(step.hypothesis)
            grown = _concat(xs, _singleton(value))
            old_entries = _rewrite(p, p.symm(old.left()), old.right(),
                                   lambda n: _constant_entries(xs, n, value))
            entries = p.apply(_append_constant, xs, value, old_entries)
            next_size = _linear_eq(p, length(xs) + 1, k + 1, old.left())
            entries = _rewrite(p, next_size, entries,
                               lambda n: _constant_entries(grown, n, value))
            grown_size = p.order("seq_concat_len", xs, _singleton(value))
            grown_size = p.subst(grown_size, p.order("seq_singleton_len", value))
            step.finish(p.witness(grown, p.and_intro(p.trans(grown_size, next_size), entries)))
    return induction.result
