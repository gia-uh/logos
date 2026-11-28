"""Checked facts used when adjoining one vertex to a numbered subtree."""

import logos
from logos import Int, Seq, chain, exists, forall, length, lit, nth
from logos.domains.graph_theory import _append, _edge, _last_index, _linear_eq, _parent_edge, _parents_before_children, _path_edges, _path_vertices, _read_last, _read_old, _rewrite, _vertex
from logos.domains._numbering_update import (
    _numbering_update_keeps_length, _numbering_update_reads_new_value, _numbering_update_reads_other_value, _replace_entry,
)
from logos.kernel import OrIntroL, OrIntroR
from logos.sequence import _concat, _singleton
from logos.domains._simple_paths import (
    _acyclic, _append_length, _avoids, _distinct_vertices, _new_vertex_cannot_join_both_ends,
    _extend_simple_path, _selected, _simple_path, _singleton_simple_path,
)


def _selected_along(mask, path):
    return forall(Int, lambda k: chain(lit(0) <= k, k < length(path),
                                      _selected(mask, nth(path, k))))


@logos.theorem
def _previously_selected_stays_selected(mask: Seq, added: Int, number: Int, u: Int):
    return chain(_vertex(length(mask), added), _vertex(length(mask), u),
                 ~_selected(mask, added), _selected(mask, u),
                 _selected(_replace_entry(mask, added, number), u))


@_previously_selected_stays_selected.proof
def _prove_previous_selection(p, mask, added, number, u):
    at_added = p.assume(_vertex(length(mask), added))
    at_u = p.assume(_vertex(length(mask), u))
    fresh = p.assume(~_selected(mask, added))
    selected = p.assume(_selected(mask, u))
    with p.negate(~(added == u)) as different:
        same = _rewrite(p, p.symm(different.assumption), selected, lambda j: _selected(mask, j))
        different.finish(p.not_elim(fresh, same))
    unchanged = p.apply(_numbering_update_reads_other_value, mask, added, number, u,
                        at_added.left(), at_added.right(), at_u.left(), at_u.right(),
                        different.result)
    return _rewrite(p, p.symm(unchanged), selected, lambda value: lit(-1) < value)


@logos.theorem
def _selected_path_avoids_unselected(mask: Seq, path: Seq, u: Int):
    return chain(_selected_along(mask, path), ~_selected(mask, u), _avoids(path, u))


@_selected_path_avoids_unselected.proof
def _prove_selected_path_avoids_unselected(p, mask, path, u):
    inside = p.assume(_selected_along(mask, path))
    outside = p.assume(~_selected(mask, u))
    with p.fix("i") as fixed:
        i = fixed.variable
        lower = p.assume(lit(0) <= i)
        upper = p.assume(i < length(path))
        selected = p.apply(inside, i, lower, upper)
        with p.negate() as unequal:
            same = _rewrite(p, unequal.assumption, selected, lambda v: _selected(mask, v))
            unequal.finish(p.not_elim(outside, same))
        fixed.finish(unequal.result)
    return fixed.result


def _selected_paths(order, adjacency, mask):
    return forall(Int, Int, lambda u, v: chain(
        _vertex(order, u), _vertex(order, v), _selected(mask, u), _selected(mask, v),
        exists(Seq, lambda path: _simple_path(order, adjacency, path, u, v) &
               _selected_along(mask, path))))


@logos.theorem
def _attachment_is_unique(order: Int, adjacency: Seq, mask: Seq, u: Int, v: Int, added: Int):
    """A vertex outside a connected selected set has at most one neighbor inside."""
    return chain(
        _acyclic(order, adjacency), _selected_paths(order, adjacency, mask),
        _vertex(order, u), _vertex(order, v), _vertex(order, added),
        _selected(mask, u), _selected(mask, v), ~_selected(mask, added),
        _edge(order, adjacency, v, added), _edge(order, adjacency, added, u),
        ~(u == v), lit(False))


@_attachment_is_unique.proof
def _prove_attachment_is_unique(p, order, adjacency, mask, u, v, added):
    acyclic = p.assume(_acyclic(order, adjacency))
    selected_paths = p.assume(_selected_paths(order, adjacency, mask))
    valid_u = p.assume(_vertex(order, u))
    valid_v = p.assume(_vertex(order, v))
    valid_added = p.assume(_vertex(order, added))
    inside_u = p.assume(_selected(mask, u))
    inside_v = p.assume(_selected(mask, v))
    outside = p.assume(~_selected(mask, added))
    into_added = p.assume(_edge(order, adjacency, v, added))
    back_inside = p.assume(_edge(order, adjacency, added, u))
    different = p.assume(~(u == v))
    path, interior = p.obtain(p.apply(selected_paths, u, v, valid_u, valid_v, inside_u, inside_v))
    simple = interior.left()
    size = length(path)
    endpoints = simple.left().right()
    nonempty = simple.left().left()
    one = lit(1)
    with p.contradict(one < size) as at_least_two:
        at_most_one = p.order("not_lt_le", one, size, using=[at_least_two.assumption])
        at_least_one = p.order("lt_succ_le", 0, size, using=[nonempty])
        zero = _linear_eq(p, size - 1, lit(0), at_most_one, at_least_one)
        end_at_first = _rewrite(p, zero, endpoints.right(), lambda k: nth(path, k) == v)
        same = p.trans(p.symm(endpoints.left()), end_at_first)
        at_least_two.finish(p.not_elim(different, same))
    long = p.linear(lit(2) <= size, using=[
        p.order("lt_succ_le", one, size, using=[at_least_two.result])])
    fresh = p.apply(_selected_path_avoids_unselected, mask, path, added, interior.right(), outside)
    into_added = _rewrite(p, p.symm(endpoints.right()), into_added,
                          lambda j: _edge(order, adjacency, j, added))
    back_inside = _rewrite(p, p.symm(endpoints.left()), back_inside,
                           lambda j: _edge(order, adjacency, added, j))
    return p.apply(_new_vertex_cannot_join_both_ends, order, adjacency, path, added,
                   acyclic, long, simple.right().left(), simple.right().right().left(),
                   simple.right().right().right(), valid_added, fresh, into_added, back_inside)


def _prepend(path, v):
    return _concat(_singleton(v), path)


def _prepend_length(p, path, v):
    equation = p.order("seq_concat_len", _singleton(v), path)
    return p.subst(equation, p.order("seq_singleton_len", v))


def _prepend_first(p, path, v):
    zero = lit(0)
    nonnegative = p.linear(zero <= 0)
    one = p.order("seq_singleton_len", v)
    below = p.linear(zero < length(_singleton(v)), using=[one])
    first = p.order("seq_concat_left_at", _singleton(v), path, zero,
                    using=[p.and_intro(nonnegative, below)])
    return p.trans(first, p.order("seq_singleton_at", v))


def _prepend_shifted(p, path, v, i, lower, upper):
    singleton = _singleton(v)
    one = p.order("seq_singleton_len", v)
    shifted = p.order("seq_concat_right_at", singleton, path, i,
                      using=[p.and_intro(lower, upper)])
    new_index = _linear_eq(p, length(singleton) + i, i + 1, one)
    return _rewrite(p, new_index, shifted,
                    lambda k: nth(_prepend(path, v), k) == nth(path, i))


@logos.theorem
def _prepend_reads_old_positions(path: Seq, v: Int, i: Int):
    return chain(lit(0) <= i, i < length(path),
                 nth(_prepend(path, v), i + 1) == nth(path, i))


@_prepend_reads_old_positions.proof
def _prove_prepend_reads_old_positions(p, path, v, i):
    lower = p.assume(lit(0) <= i)
    upper = p.assume(i < length(path))
    return _prepend_shifted(p, path, v, i, lower, upper)


def _prepend_positive(p, path, v, i, positive, upper):
    old_index = i - 1
    one_le = p.order("lt_succ_le", 0, i, using=[positive])
    lower = p.linear(lit(0) <= old_index, using=[one_le])
    old_upper = p.linear(old_index < length(path), using=[upper, _prepend_length(p, path, v)])
    read = _prepend_shifted(p, path, v, old_index, lower, old_upper)
    shift = _linear_eq(p, old_index + 1, i)
    return lower, old_upper, _rewrite(
        p, shift, read, lambda k: nth(_prepend(path, v), k) == nth(path, old_index))


def _zero_index(p, i, lower, not_positive):
    upper = p.order("not_lt_le", 0, i, using=[not_positive])
    return p.order("le_antisymm", i, 0, using=[upper, lower])


@logos.theorem
def _prepend_path_vertices(order: Int, path: Seq, v: Int):
    return chain(_path_vertices(order, path), _vertex(order, v),
                 _path_vertices(order, _prepend(path, v)))


@_prepend_path_vertices.proof
def _prove_prepend_vertices(p, order, path, v):
    vertices = p.assume(_path_vertices(order, path))
    new = p.assume(_vertex(order, v))
    grown = _prepend(path, v)
    with p.fix("i") as fixed:
        i = fixed.variable
        lower = p.assume(lit(0) <= i)
        upper = p.assume(i < length(grown))
        with p.cases(p.order("lt_decidable", 0, i)) as cases:
            with cases.left() as positive:
                prev_lower, prev_upper, read = _prepend_positive(p, path, v, i, positive, upper)
                old = p.apply(vertices, i - 1, prev_lower, prev_upper)
                cases.finish(_rewrite(p, p.symm(read), old, lambda x: _vertex(order, x)))
            with cases.right() as not_positive:
                zero = _zero_index(p, i, lower, not_positive)
                read = _rewrite(p, p.symm(zero), _prepend_first(p, path, v),
                                lambda j: nth(grown, j) == v)
                cases.finish(_rewrite(p, p.symm(read), new, lambda x: _vertex(order, x)))
        fixed.finish(cases.result)
    return fixed.result


@logos.theorem
def _prepend_path_edges(order: Int, adjacency: Seq, path: Seq, v: Int):
    return chain(_path_edges(order, adjacency, path), _edge(order, adjacency, v, nth(path, 0)),
                 _path_edges(order, adjacency, _prepend(path, v)))


@_prepend_path_edges.proof
def _prove_prepend_edges(p, order, adjacency, path, v):
    old_edges = p.assume(_path_edges(order, adjacency, path))
    added = p.assume(_edge(order, adjacency, v, nth(path, 0)))
    grown = _prepend(path, v)
    with p.fix("i") as fixed:
        i = fixed.variable
        lower = p.assume(lit(0) <= i)
        upper = p.assume(i + 1 < length(grown))
        second_positive = p.linear(lit(0) < i + 1, using=[lower])
        _, second_upper, second = _prepend_positive(p, path, v, i + 1, second_positive, upper)
        second_index = _linear_eq(p, i + 1 - 1, i)
        second = _rewrite(p, second_index, second,
                          lambda j: nth(grown, i + 1) == nth(path, j))
        with p.cases(p.order("lt_decidable", 0, i)) as cases:
            with cases.left() as positive:
                first_upper = p.linear(i < length(grown), using=[upper])
                prev_lower, _, first = _prepend_positive(p, path, v, i, positive, first_upper)
                next_index = _linear_eq(p, i + 1 - 1, (i - 1) + 1)
                next_upper = _rewrite(p, next_index, second_upper, lambda j: j < length(path))
                old_edge = p.apply(old_edges, i - 1, prev_lower, next_upper)
                old_edge = _rewrite(p, _linear_eq(p, (i - 1) + 1, i), old_edge,
                                    lambda j: _edge(order, adjacency, nth(path, i - 1), nth(path, j)))
                edge = _rewrite(p, p.symm(first), old_edge,
                                lambda x: _edge(order, adjacency, x, nth(path, i)))
                cases.finish(_rewrite(p, p.symm(second), edge,
                                      lambda y: _edge(order, adjacency, nth(grown, i), y)))
            with cases.right() as not_positive:
                zero = _zero_index(p, i, lower, not_positive)
                first = _rewrite(p, p.symm(zero), _prepend_first(p, path, v),
                                 lambda j: nth(grown, j) == v)
                old_edge = _rewrite(p, p.symm(zero), added,
                                    lambda j: _edge(order, adjacency, v, nth(path, j)))
                edge = _rewrite(p, p.symm(first), old_edge,
                                lambda x: _edge(order, adjacency, x, nth(path, i)))
                cases.finish(_rewrite(p, p.symm(second), edge,
                                      lambda y: _edge(order, adjacency, nth(grown, i), y)))
        fixed.finish(cases.result)
    return fixed.result


@logos.theorem
def _prepend_path_distinct(path: Seq, v: Int):
    grown = _prepend(path, v)
    return chain(_distinct_vertices(path, length(path)), _avoids(path, v),
                 _distinct_vertices(grown, length(grown)))


@_prepend_path_distinct.proof
def _prove_prepend_distinct(p, path, v):
    distinct = p.assume(_distinct_vertices(path, length(path)))
    fresh = p.assume(_avoids(path, v))
    grown = _prepend(path, v)
    with p.fix("i") as first:
        i = first.variable
        with p.fix("j") as second:
            j = second.variable
            lower = p.assume(lit(0) <= i)
            before = p.assume(i < j)
            upper = p.assume(j < length(grown))
            j_positive = p.linear(lit(0) < j, using=[lower, before])
            old_j_lower, old_j_upper, read_j = _prepend_positive(p, path, v, j, j_positive, upper)
            with p.cases(p.order("lt_decidable", 0, i)) as cases:
                with cases.left() as positive:
                    i_upper = p.linear(i < length(grown), using=[before, upper])
                    old_i_lower, _, read_i = _prepend_positive(p, path, v, i, positive, i_upper)
                    old_before = p.linear(i - 1 < j - 1, using=[before])
                    diff = p.apply(distinct, i - 1, j - 1, old_i_lower, old_before, old_j_upper)
                    diff = _rewrite(p, p.symm(read_i), diff, lambda x: ~(x == nth(path, j - 1)))
                    cases.finish(_rewrite(p, p.symm(read_j), diff, lambda y: ~(nth(grown, i) == y)))
                with cases.right() as not_positive:
                    zero = _zero_index(p, i, lower, not_positive)
                    read_i = _rewrite(p, p.symm(zero), _prepend_first(p, path, v),
                                      lambda k: nth(grown, k) == v)
                    old_diff = p.apply(fresh, j - 1, old_j_lower, old_j_upper)
                    with p.negate() as different:
                        same = _rewrite(p, read_i, different.assumption,
                                        lambda x: x == nth(grown, j))
                        same = _rewrite(p, read_j, same, lambda y: v == y)
                        different.finish(p.not_elim(old_diff, p.symm(same)))
                    cases.finish(different.result)
            second.finish(cases.result)
        first.finish(second.result)
    return first.result


@logos.theorem
def _prepend_simple_path(order: Int, adjacency: Seq, path: Seq, u: Int, v: Int, w: Int):
    return chain(_simple_path(order, adjacency, path, u, v), _vertex(order, w),
                 _avoids(path, w), _edge(order, adjacency, w, u),
                 _simple_path(order, adjacency, _prepend(path, w), w, v))


@_prepend_simple_path.proof
def _prove_prepend_simple_path(p, order, adjacency, path, u, v, w):
    old = p.assume(_simple_path(order, adjacency, path, u, v))
    vertex = p.assume(_vertex(order, w))
    fresh = p.assume(_avoids(path, w))
    edge = p.assume(_edge(order, adjacency, w, u))
    grown = _prepend(path, w)
    positive = old.left().left()
    endpoints = old.left().right()
    grown_size = _prepend_length(p, path, w)
    nonempty = p.linear(lit(0) < length(grown), using=[positive, grown_size])
    first = _prepend_first(p, path, w)
    last_index = length(grown) - 1
    last_positive = p.linear(lit(0) < last_index, using=[positive, grown_size])
    last_within = p.linear(last_index < length(grown))
    _, _, reads_last = _prepend_positive(p, path, w, last_index, last_positive, last_within)
    old_index = _linear_eq(p, last_index - 1, length(path) - 1, grown_size)
    reads_last = _rewrite(p, old_index, reads_last,
                          lambda j: nth(grown, last_index) == nth(path, j))
    last = p.trans(reads_last, endpoints.right())
    vertices = p.apply(_prepend_path_vertices, order, path, w, old.right().left(), vertex)
    edge = _rewrite(p, p.symm(endpoints.left()), edge, lambda x: _edge(order, adjacency, w, x))
    edges = p.apply(_prepend_path_edges, order, adjacency, path, w, old.right().right().left(), edge)
    distinct = p.apply(_prepend_path_distinct, path, w, old.right().right().right(), fresh)
    return p.and_intro(p.and_intro(nonempty, p.and_intro(first, last)),
                       p.and_intro(vertices, p.and_intro(edges, distinct)))


@logos.theorem
def _newly_selected_gets_number(mask: Seq, added: Int, number: Int):
    return chain(_vertex(length(mask), added), lit(-1) < number,
                 _selected(_replace_entry(mask, added, number), added))


@_newly_selected_gets_number.proof
def _prove_new_selection(p, mask, added, number):
    valid = p.assume(_vertex(length(mask), added))
    active = p.assume(lit(-1) < number)
    assigned = p.apply(_numbering_update_reads_new_value, mask, added, number,
                       valid.left(), valid.right())
    return _rewrite(p, p.symm(assigned), active, lambda value: lit(-1) < value)


@logos.theorem
def _selected_path_survives_update(mask: Seq, path: Seq, added: Int, number: Int):
    return chain(_vertex(length(mask), added), ~_selected(mask, added),
                 _path_vertices(length(mask), path), _selected_along(mask, path),
                 _selected_along(_replace_entry(mask, added, number), path))


@_selected_path_survives_update.proof
def _prove_selected_path_survives_update(p, mask, path, added, number):
    valid_added = p.assume(_vertex(length(mask), added))
    outside = p.assume(~_selected(mask, added))
    vertices = p.assume(_path_vertices(length(mask), path))
    selected = p.assume(_selected_along(mask, path))
    with p.fix("k") as fixed:
        k = fixed.variable
        lower = p.assume(lit(0) <= k)
        upper = p.assume(k < length(path))
        vertex = p.apply(vertices, k, lower, upper)
        included = p.apply(selected, k, lower, upper)
        fixed.finish(p.apply(_previously_selected_stays_selected, mask, added, number,
                             nth(path, k), valid_added, vertex, outside, included))
    return fixed.result


@logos.theorem
def _selected_path_append(mask: Seq, path: Seq, v: Int):
    return chain(_selected_along(mask, path), _selected(mask, v),
                 _selected_along(mask, _append(path, v)))


@_selected_path_append.proof
def _prove_selected_path_append(p, mask, path, v):
    inside = p.assume(_selected_along(mask, path))
    new = p.assume(_selected(mask, v))
    grown = _append(path, v)
    with p.fix("k") as fixed:
        k = fixed.variable
        lower = p.assume(lit(0) <= k)
        upper = p.assume(k < length(grown))
        with p.cases(p.order("lt_decidable", k, length(path))) as cases:
            with cases.left() as before:
                old = p.apply(inside, k, lower, before)
                read = _read_old(p, path, v, k, lower, before)
                cases.finish(_rewrite(p, p.symm(read), old, lambda x: _selected(mask, x)))
            with cases.right() as not_before:
                bound = p.subst(upper, _append_length(p, path, v))
                exact = _last_index(p, k, length(path), not_before, bound)
                read = _rewrite(p, p.symm(exact), _read_last(p, path, v),
                                lambda j: nth(grown, j) == v)
                cases.finish(_rewrite(p, p.symm(read), new, lambda x: _selected(mask, x)))
        fixed.finish(cases.result)
    return fixed.result


@logos.theorem
def _selected_path_prepend(mask: Seq, path: Seq, v: Int):
    return chain(_selected_along(mask, path), _selected(mask, v),
                 _selected_along(mask, _prepend(path, v)))


@_selected_path_prepend.proof
def _prove_selected_path_prepend(p, mask, path, v):
    inside = p.assume(_selected_along(mask, path))
    new = p.assume(_selected(mask, v))
    grown = _prepend(path, v)
    with p.fix("k") as fixed:
        k = fixed.variable
        lower = p.assume(lit(0) <= k)
        upper = p.assume(k < length(grown))
        with p.cases(p.order("lt_decidable", 0, k)) as cases:
            with cases.left() as positive:
                old_lower, old_upper, read = _prepend_positive(p, path, v, k, positive, upper)
                old = p.apply(inside, k - 1, old_lower, old_upper)
                cases.finish(_rewrite(p, p.symm(read), old, lambda x: _selected(mask, x)))
            with cases.right() as not_positive:
                zero = _zero_index(p, k, lower, not_positive)
                read = _rewrite(p, p.symm(zero), _prepend_first(p, path, v),
                                lambda j: nth(grown, j) == v)
                cases.finish(_rewrite(p, p.symm(read), new, lambda x: _selected(mask, x)))
        fixed.finish(cases.result)
    return fixed.result


@logos.theorem
def _selected_singleton(mask: Seq, v: Int):
    return _selected(mask, v) >> _selected_along(mask, _singleton(v))


@_selected_singleton.proof
def _prove_selected_singleton(p, mask, v):
    selected = p.assume(_selected(mask, v))
    singleton = _singleton(v)
    with p.fix("k") as fixed:
        k = fixed.variable
        lower = p.assume(lit(0) <= k)
        upper = p.assume(k < length(singleton))
        before_one = p.linear(k < lit(0) + 1, using=[upper, p.order("seq_singleton_len", v)])
        at_most_zero = p.order("lt_add_one_le", k, 0, using=[before_one])
        zero = p.order("le_antisymm", k, 0, using=[at_most_zero, lower])
        read = _rewrite(p, p.symm(zero), p.order("seq_singleton_at", v),
                        lambda i: nth(singleton, i) == v)
        fixed.finish(_rewrite(p, p.symm(read), selected, lambda x: _selected(mask, x)))
    return fixed.result


@logos.theorem
def _new_selection_identifies_added(mask: Seq, added: Int, number: Int, u: Int):
    return chain(_vertex(length(mask), added), _vertex(length(mask), u), ~_selected(mask, u),
                 _selected(_replace_entry(mask, added, number), u), u == added)


@_new_selection_identifies_added.proof
def _prove_new_selection_identity(p, mask, added, number, u):
    at_added = p.assume(_vertex(length(mask), added))
    at_u = p.assume(_vertex(length(mask), u))
    prior = p.assume(~_selected(mask, u))
    current = p.assume(_selected(_replace_entry(mask, added, number), u))

    def contradiction(different):
        unchanged = p.apply(_numbering_update_reads_other_value, mask, added, number, u,
                            at_added.left(), at_added.right(), at_u.left(), at_u.right(),
                            different)
        old_selection = _rewrite(p, unchanged, current, lambda value: lit(-1) < value)
        return p.not_elim(prior, old_selection)

    with p.negate(~(added < u)) as left:
        left.finish(contradiction(p.order("lt_neq", added, u, using=[left.assumption])))
    with p.negate(~(u < added)) as right:
        diff = p.order("lt_neq", u, added, using=[right.assumption])
        with p.negate(~(added == u)) as swapped:
            swapped.finish(p.not_elim(diff, p.symm(swapped.assumption)))
        right.finish(contradiction(swapped.result))
    return p.order("eq_of_not_lt_not_lt", u, added, using=[left.result, right.result])


def _interior_path_claim(order, adjacency, mask, u, v):
    return exists(Seq, lambda path: _simple_path(order, adjacency, path, u, v) &
                  _selected_along(mask, path))


@logos.theorem
def _attachment_preserves_connectivity(order: Int, adjacency: Seq, mask: Seq,
                                       parent: Int, added: Int, number: Int):
    return chain(
        length(mask) == order, _selected_paths(order, adjacency, mask),
        _vertex(order, parent), _vertex(order, added), _selected(mask, parent),
        ~_selected(mask, added), lit(-1) < number,
        _edge(order, adjacency, parent, added), _edge(order, adjacency, added, parent),
        _selected_paths(order, adjacency, _replace_entry(mask, added, number)))


@_attachment_preserves_connectivity.proof
def _prove_attachment_preserves_connectivity(p, order, adjacency, mask, parent, added, number):
    size = p.assume(length(mask) == order)
    connected = p.assume(_selected_paths(order, adjacency, mask))
    valid_parent = p.assume(_vertex(order, parent))
    valid_added = p.assume(_vertex(order, added))
    parent_selected = p.assume(_selected(mask, parent))
    fresh = p.assume(~_selected(mask, added))
    number_in_use = p.assume(lit(-1) < number)
    into_added = p.assume(_edge(order, adjacency, parent, added))
    out_of_added = p.assume(_edge(order, adjacency, added, parent))
    grown = _replace_entry(mask, added, number)

    def in_mask(valid, vertex):
        return _rewrite(p, p.symm(size), valid, lambda n: _vertex(n, vertex))

    added_in_mask = in_mask(valid_added, added)
    new_selected = p.apply(_newly_selected_gets_number, mask, added, number,
                           added_in_mask, number_in_use)

    def keep(path, simple, inside):
        valid_vertices = _rewrite(p, p.symm(size), simple.right().left(),
                                  lambda n: _path_vertices(n, path))
        return p.apply(_selected_path_survives_update, mask, path, added, number,
                       added_in_mask, fresh, valid_vertices, inside)

    def identify(vertex, valid, prior, current):
        return p.apply(_new_selection_identifies_added, mask, added, number, vertex,
                       added_in_mask, in_mask(valid, vertex), prior, current)

    def pack(path, first, last, simple, inside):
        return p.exists(_interior_path_claim(order, adjacency, grown, first, last),
                        path, p.and_intro(simple, inside))

    with p.fix("u") as start:
        u = start.variable
        with p.fix("v") as finish:
            v = finish.variable
            valid_u = p.assume(_vertex(order, u))
            valid_v = p.assume(_vertex(order, v))
            current_u = p.assume(_selected(grown, u))
            current_v = p.assume(_selected(grown, v))
            with p.cases(p.order("lt_decidable", -1, nth(mask, u))) as source:
                with source.left() as old_u:
                    with p.cases(p.order("lt_decidable", -1, nth(mask, v))) as target:
                        with target.left() as old_v:
                            path, old = p.obtain(p.apply(connected, u, v,
                                                         valid_u, valid_v, old_u, old_v))
                            target.finish(pack(path, u, v, old.left(),
                                               keep(path, old.left(), old.right())))
                        with target.right() as new_v:
                            v_is_added = identify(v, valid_v, new_v, current_v)
                            path, old = p.obtain(p.apply(connected, u, parent, valid_u,
                                                         valid_parent, old_u, parent_selected))
                            avoids = p.apply(_selected_path_avoids_unselected, mask, path, added,
                                             old.right(), fresh)
                            simple = p.apply(_extend_simple_path, order, adjacency, path, u,
                                             parent, added, old.left(), valid_added, avoids, into_added)
                            inside = p.apply(_selected_path_append, grown, path, added,
                                             keep(path, old.left(), old.right()), new_selected)
                            proof = pack(_append(path, added), u, added, simple, inside)
                            target.finish(_rewrite(p, p.symm(v_is_added), proof,
                                          lambda w: _interior_path_claim(order, adjacency, grown, u, w)))
                    source.finish(target.result)
                with source.right() as new_u:
                    u_is_added = identify(u, valid_u, new_u, current_u)
                    with p.cases(p.order("lt_decidable", -1, nth(mask, v))) as target:
                        with target.left() as old_v:
                            path, old = p.obtain(p.apply(connected, parent, v, valid_parent,
                                                         valid_v, parent_selected, old_v))
                            avoids = p.apply(_selected_path_avoids_unselected, mask, path, added,
                                             old.right(), fresh)
                            simple = p.apply(_prepend_simple_path, order, adjacency, path,
                                             parent, v, added, old.left(), valid_added, avoids, out_of_added)
                            inside = p.apply(_selected_path_prepend, grown, path, added,
                                             keep(path, old.left(), old.right()), new_selected)
                            proof = pack(_prepend(path, added), added, v, simple, inside)
                            target.finish(_rewrite(p, p.symm(u_is_added), proof,
                                          lambda w: _interior_path_claim(order, adjacency, grown, w, v)))
                        with target.right() as new_v:
                            v_is_added = identify(v, valid_v, new_v, current_v)
                            simple = p.apply(_singleton_simple_path, order, adjacency, added, valid_added)
                            inside = p.apply(_selected_singleton, grown, added, new_selected)
                            proof = pack(_singleton(added), added, added, simple, inside)
                            proof = _rewrite(p, p.symm(u_is_added), proof,
                                             lambda w: _interior_path_claim(order, adjacency, grown, w, added))
                            target.finish(_rewrite(p, p.symm(v_is_added), proof,
                                          lambda w: _interior_path_claim(order, adjacency, grown, u, w)))
                    source.finish(target.result)
            finish.finish(source.result)
        start.finish(finish.result)
    return start.result


@logos.theorem
def _append_parent_preserves_order(parents: Seq, parent: Int):
    size = length(parents)
    return chain(_parents_before_children(parents), _vertex(size, parent),
                 _parents_before_children(_append(parents, parent)))


@_append_parent_preserves_order.proof
def _prove_parent_order_extension(p, parents, parent):
    ordered = p.assume(_parents_before_children(parents))
    valid_parent = p.assume(_vertex(length(parents), parent))
    size = length(parents)
    grown = _append(parents, parent)
    with p.fix("j") as fixed:
        j = fixed.variable
        positive = p.assume(lit(0) < j)
        upper = p.assume(j < length(grown))
        with p.cases(p.order("lt_decidable", j, size)) as cases:
            with cases.left() as old:
                bound = p.apply(ordered, j, positive, old)
                lower = p.linear(lit(0) <= j, using=[positive])
                read = _read_old(p, parents, parent, j, lower, old)
                cases.finish(_rewrite(p, p.symm(read), bound,
                                      lambda i: _vertex(j, i)))
            with cases.right() as new:
                before_end = p.subst(upper, _append_length(p, parents, parent))
                index = _last_index(p, j, size, new, before_end)
                read = _rewrite(p, p.symm(index), _read_last(p, parents, parent),
                                lambda i: nth(grown, i) == parent)
                bound = _rewrite(p, p.symm(index), valid_parent, lambda n: _vertex(n, parent))
                cases.finish(_rewrite(p, p.symm(read), bound,
                                      lambda i: _vertex(j, i)))
        fixed.finish(cases.result)
    return fixed.result


def _selected_numbers_in_range(order, mask, size):
    return forall(Int, lambda u: chain(
        _vertex(order, u), _selected(mask, u), _vertex(size, nth(mask, u))))


@logos.theorem
def _attachment_preserves_number_range(order: Int, mask: Seq, added: Int, size: Int):
    grown = _replace_entry(mask, added, size)
    return chain(length(mask) == order, _vertex(order, added), ~_selected(mask, added),
                 lit(0) <= size, _selected_numbers_in_range(order, mask, size),
                 _selected_numbers_in_range(order, grown, size + 1))


@_attachment_preserves_number_range.proof
def _prove_number_range_extension(p, order, mask, added, size):
    well_sized = p.assume(length(mask) == order)
    added_vertex = p.assume(_vertex(order, added))
    fresh = p.assume(~_selected(mask, added))
    nonnegative = p.assume(lit(0) <= size)
    old_numbers = p.assume(_selected_numbers_in_range(order, mask, size))
    grown = _replace_entry(mask, added, size)
    at_added = _rewrite(p, p.symm(well_sized), added_vertex, lambda n: _vertex(n, added))
    assigned = p.apply(_numbering_update_reads_new_value, mask, added, size,
                       at_added.left(), at_added.right())
    with p.fix("u") as fixed:
        u = fixed.variable
        valid_u = p.assume(_vertex(order, u))
        selected = p.assume(_selected(grown, u))
        at_u = _rewrite(p, p.symm(well_sized), valid_u, lambda n: _vertex(n, u))
        with p.cases(p.order("lt_decidable", -1, nth(mask, u))) as cases:
            with cases.left() as old:
                previous = p.apply(old_numbers, u, valid_u, old)
                with p.negate(~(added == u)) as different:
                    same = _rewrite(p, p.symm(different.assumption), old,
                                    lambda j: _selected(mask, j))
                    different.finish(p.not_elim(fresh, same))
                old_read = p.apply(_numbering_update_reads_other_value, mask, added, size, u,
                                   at_added.left(), at_added.right(), at_u.left(), at_u.right(),
                                   different.result)
                within = p.and_intro(previous.left(),
                                     p.linear(nth(mask, u) < size + 1, using=[previous.right()]))
                cases.finish(_rewrite(p, p.symm(old_read), within,
                                      lambda n: _vertex(size + 1, n)))
            with cases.right() as not_old:
                is_added = p.apply(_new_selection_identifies_added, mask, added, size, u,
                                   at_added, at_u, not_old, selected)
                read = _rewrite(p, p.symm(is_added), assigned, lambda j: nth(grown, j) == size)
                upper = p.linear(size < size + 1)
                cases.finish(_rewrite(p, p.symm(read), p.and_intro(nonnegative, upper),
                                      lambda n: _vertex(size + 1, n)))
        fixed.finish(cases.result)
    return fixed.result


def _parent_links(parents, i, j):
    return _parent_edge(parents, i, j) | _parent_edge(parents, j, i)


def _orient_parent(p, parents, i, j, fact, *, child_is_first):
    left = _parent_edge(parents, i, j)
    right = _parent_edge(parents, j, i)
    term = OrIntroL(fact.proof, right) if child_is_first else OrIntroR(left, fact.proof)
    return p._fact(left | right, term)


@logos.theorem
def _append_preserves_parent_links(parents: Seq, parent: Int, i: Int, j: Int):
    return chain(_vertex(length(parents), i), _vertex(length(parents), j),
                 _parent_links(parents, i, j), _parent_links(_append(parents, parent), i, j))


@_append_preserves_parent_links.proof
def _prove_preserved_parent_links(p, parents, parent, i, j):
    in_i = p.assume(_vertex(length(parents), i))
    in_j = p.assume(_vertex(length(parents), j))
    old = p.assume(_parent_links(parents, i, j))
    grown = _append(parents, parent)
    with p.cases(old) as cases:
        with cases.left() as child:
            read = _read_old(p, parents, parent, i, in_i.left(), in_i.right())
            same = _rewrite(p, p.symm(read), child.right(), lambda value: value == j)
            cases.finish(_orient_parent(p, grown, i, j, p.and_intro(child.left(), same),
                                        child_is_first=True))
        with cases.right() as child:
            read = _read_old(p, parents, parent, j, in_j.left(), in_j.right())
            same = _rewrite(p, p.symm(read), child.right(), lambda value: value == i)
            cases.finish(_orient_parent(p, grown, i, j, p.and_intro(child.left(), same),
                                        child_is_first=False))
    return cases.result


def _numbered_edges_for_selection(order, adjacency, parents, mask):
    return forall(Int, Int, lambda u, v: chain(
        _vertex(order, u), _vertex(order, v), _selected(mask, u), _selected(mask, v),
        _edge(order, adjacency, u, v),
        _parent_links(parents, nth(mask, u), nth(mask, v))))


def _symmetric(order, adjacency):
    return forall(Int, Int, lambda u, v: chain(
        _vertex(order, u), _vertex(order, v), _edge(order, adjacency, u, v),
        _edge(order, adjacency, v, u)))


def _irreflexive(order, adjacency):
    return forall(Int, lambda u: _vertex(order, u) >> ~_edge(order, adjacency, u, u))


def _equal_from_excluding_inequalities(p, a, b, refute):
    with p.negate(~(a < b)) as left:
        unequal = p.order("lt_neq", a, b, using=[left.assumption])
        left.finish(refute(unequal))
    with p.negate(~(b < a)) as right:
        reversed_unequal = p.order("lt_neq", b, a, using=[right.assumption])
        with p.negate(~(a == b)) as unequal:
            unequal.finish(p.not_elim(reversed_unequal, p.symm(unequal.assumption)))
        right.finish(refute(unequal.result))
    return p.order("eq_of_not_lt_not_lt", a, b, using=[right.result, left.result])


@logos.theorem
def _only_new_edge_goes_to_parent(order: Int, adjacency: Seq, parents: Seq, mask: Seq,
                                 parent: Int, added: Int, old_vertex: Int):
    number = length(parents)
    grown = _replace_entry(mask, added, number)
    return chain(
        length(mask) == order, lit(0) < number, _acyclic(order, adjacency),
        _selected_paths(order, adjacency, mask), _vertex(order, parent),
        _vertex(order, added), _vertex(order, old_vertex), _selected(mask, parent),
        _selected(mask, old_vertex), ~_selected(mask, added),
        _edge(order, adjacency, parent, added), _edge(order, adjacency, added, old_vertex),
        _parent_edge(_append(parents, nth(mask, parent)), nth(grown, added), nth(grown, old_vertex)))


@_only_new_edge_goes_to_parent.proof
def _prove_only_new_edge(p, order, adjacency, parents, mask, parent, added, old_vertex):
    well_sized = p.assume(length(mask) == order)
    positive = p.assume(lit(0) < length(parents))
    acyclic = p.assume(_acyclic(order, adjacency))
    connected = p.assume(_selected_paths(order, adjacency, mask))
    valid_parent = p.assume(_vertex(order, parent))
    valid_added = p.assume(_vertex(order, added))
    valid_old = p.assume(_vertex(order, old_vertex))
    parent_selected = p.assume(_selected(mask, parent))
    old_selected = p.assume(_selected(mask, old_vertex))
    fresh = p.assume(~_selected(mask, added))
    parent_to_added = p.assume(_edge(order, adjacency, parent, added))
    added_to_old = p.assume(_edge(order, adjacency, added, old_vertex))

    def cycle(unequal):
        return p.apply(_attachment_is_unique, order, adjacency, mask, old_vertex,
                       parent, added, acyclic, connected, valid_old, valid_parent, valid_added,
                       old_selected, parent_selected, fresh, parent_to_added, added_to_old, unequal)

    chosen = _equal_from_excluding_inequalities(p, old_vertex, parent, cycle)
    number = length(parents)
    called_parent = nth(mask, parent)
    grown = _replace_entry(mask, added, number)
    new_parents = _append(parents, called_parent)
    valid_index = _rewrite(p, p.symm(well_sized), valid_added, lambda n: _vertex(n, added))
    old_index = _rewrite(p, p.symm(well_sized), valid_old, lambda n: _vertex(n, old_vertex))
    with p.negate(~(added == old_vertex)) as different:
        same = _rewrite(p, p.symm(different.assumption), old_selected, lambda x: _selected(mask, x))
        different.finish(p.not_elim(fresh, same))
    assigned = p.apply(_numbering_update_reads_new_value, mask, added, number,
                       valid_index.left(), valid_index.right())
    unchanged = p.apply(_numbering_update_reads_other_value, mask, added, number,
                        old_vertex, valid_index.left(), valid_index.right(),
                        old_index.left(), old_index.right(), different.result)
    last = _read_last(p, parents, called_parent)
    at_child = _rewrite(p, p.symm(assigned), last, lambda i: nth(new_parents, i) == called_parent)
    at_old = _rewrite(p, p.symm(chosen), at_child,
                      lambda x: nth(new_parents, nth(grown, added)) == nth(mask, x))
    reads_parent = p.trans(at_old, p.symm(unchanged))
    nonroot = _rewrite(p, p.symm(assigned), positive, lambda i: lit(0) < i)
    return p.and_intro(nonroot, reads_parent)


@logos.theorem
def _attachment_preserves_edges(order: Int, adjacency: Seq, parents: Seq, mask: Seq,
                                parent: Int, added: Int):
    size = length(parents)
    grown = _replace_entry(mask, added, size)
    return chain(length(mask) == order, lit(0) < size,
                 _symmetric(order, adjacency), _irreflexive(order, adjacency),
                 _acyclic(order, adjacency), _selected_paths(order, adjacency, mask),
                 _vertex(order, parent), _vertex(order, added),
                 _selected(mask, parent), ~_selected(mask, added),
                 _edge(order, adjacency, parent, added),
                 _selected_numbers_in_range(order, mask, size),
                 _numbered_edges_for_selection(order, adjacency, parents, mask),
                 _numbered_edges_for_selection(order, adjacency,
                                               _append(parents, nth(mask, parent)), grown))


@_attachment_preserves_edges.proof
def _prove_attachment_preserves_edges(p, order, adjacency, parents, mask, parent, added):
    size = length(parents)
    mask_shape = p.assume(length(mask) == order)
    has_root = p.assume(lit(0) < size)
    symmetry = p.assume(_symmetric(order, adjacency))
    no_loops = p.assume(_irreflexive(order, adjacency))
    acyclic = p.assume(_acyclic(order, adjacency))
    connected = p.assume(_selected_paths(order, adjacency, mask))
    valid_parent = p.assume(_vertex(order, parent))
    valid_added = p.assume(_vertex(order, added))
    inside_parent = p.assume(_selected(mask, parent))
    fresh = p.assume(~_selected(mask, added))
    into_added = p.assume(_edge(order, adjacency, parent, added))
    number_range = p.assume(_selected_numbers_in_range(order, mask, size))
    old_edges = p.assume(_numbered_edges_for_selection(order, adjacency, parents, mask))
    grown = _replace_entry(mask, added, size)
    new_parents = _append(parents, nth(mask, parent))

    def in_mask(fact, vertex):
        return _rewrite(p, p.symm(mask_shape), fact, lambda n: _vertex(n, vertex))

    added_index = in_mask(valid_added, added)

    def identify(vertex, valid, prior, current):
        return p.apply(_new_selection_identifies_added, mask, added, size, vertex,
                       added_index, in_mask(valid, vertex), prior, current)

    def old_number(vertex, valid, selected):
        with p.negate(~(added == vertex)) as different:
            at_added = _rewrite(p, p.symm(different.assumption), selected,
                                lambda x: _selected(mask, x))
            different.finish(p.not_elim(fresh, at_added))
        index = in_mask(valid, vertex)
        return p.apply(_numbering_update_reads_other_value, mask, added, size, vertex,
                       added_index.left(), added_index.right(), index.left(), index.right(),
                       different.result)

    def child_link(vertex, valid, selected, edge):
        return p.apply(_only_new_edge_goes_to_parent, order, adjacency, parents, mask,
                       parent, added, vertex, mask_shape, has_root, acyclic, connected,
                       valid_parent, valid_added, valid, inside_parent, selected, fresh,
                       into_added, edge)

    with p.fix("u") as source:
        u = source.variable
        with p.fix("v") as target:
            v = target.variable
            valid_u = p.assume(_vertex(order, u))
            valid_v = p.assume(_vertex(order, v))
            new_selected_u = p.assume(_selected(grown, u))
            new_selected_v = p.assume(_selected(grown, v))
            edge = p.assume(_edge(order, adjacency, u, v))
            i, j = nth(grown, u), nth(grown, v)
            with p.cases(p.order("lt_decidable", -1, nth(mask, u))) as cases:
                with cases.left() as old_u:
                    with p.cases(p.order("lt_decidable", -1, nth(mask, v))) as second:
                        with second.left() as old_v:
                            before = p.apply(old_edges, u, v, valid_u, valid_v, old_u, old_v, edge)
                            i_range = p.apply(number_range, u, valid_u, old_u)
                            j_range = p.apply(number_range, v, valid_v, old_v)
                            after = p.apply(_append_preserves_parent_links, parents, nth(mask, parent),
                                            nth(mask, u), nth(mask, v), i_range, j_range, before)
                            after = _rewrite(p, p.symm(old_number(u, valid_u, old_u)), after,
                                             lambda x: _parent_links(new_parents, x, nth(mask, v)))
                            second.finish(_rewrite(p, p.symm(old_number(v, valid_v, old_v)), after,
                                                    lambda y: _parent_links(new_parents, i, y)))
                        with second.right() as not_old_v:
                            v_added = identify(v, valid_v, not_old_v, new_selected_v)
                            reverse = p.apply(symmetry, u, v, valid_u, valid_v, edge)
                            reverse = _rewrite(p, v_added, reverse,
                                               lambda y: _edge(order, adjacency, y, u))
                            child = child_link(u, valid_u, old_u, reverse)
                            child = _rewrite(p, p.symm(v_added), child,
                                             lambda y: _parent_edge(new_parents, nth(grown, y), i))
                            second.finish(_orient_parent(p, new_parents, i, j, child,
                                                         child_is_first=False))
                    cases.finish(second.result)
                with cases.right() as not_old_u:
                    u_added = identify(u, valid_u, not_old_u, new_selected_u)
                    with p.cases(p.order("lt_decidable", -1, nth(mask, v))) as second:
                        with second.left() as old_v:
                            outgoing = _rewrite(p, u_added, edge,
                                                lambda x: _edge(order, adjacency, x, v))
                            child = child_link(v, valid_v, old_v, outgoing)
                            child = _rewrite(p, p.symm(u_added), child,
                                             lambda x: _parent_edge(new_parents, nth(grown, x), j))
                            second.finish(_orient_parent(p, new_parents, i, j, child,
                                                         child_is_first=True))
                        with second.right() as not_old_v:
                            v_added = identify(v, valid_v, not_old_v, new_selected_v)
                            loop = _rewrite(p, u_added, edge, lambda x: _edge(order, adjacency, x, v))
                            loop = _rewrite(p, v_added, loop, lambda y: _edge(order, adjacency, added, y))
                            second.finish(p.ex_falso(p.not_elim(p.apply(no_loops, added, valid_added), loop)))
                    cases.finish(second.result)
            target.finish(cases.result)
        source.finish(target.result)
    return source.result


def _keeps_selected(order, before, after):
    return forall(Int, lambda u: chain(_vertex(order, u), _selected(before, u), _selected(after, u)))


@logos.theorem
def _attachment_keeps_selected(order: Int, mask: Seq, added: Int, number: Int):
    return chain(length(mask) == order, _vertex(order, added), ~_selected(mask, added),
                 _keeps_selected(order, mask, _replace_entry(mask, added, number)))


@_attachment_keeps_selected.proof
def _prove_selection_preservation(p, order, mask, added, number):
    shape = p.assume(length(mask) == order)
    valid_added = p.assume(_vertex(order, added))
    fresh = p.assume(~_selected(mask, added))
    added_index = _rewrite(p, p.symm(shape), valid_added, lambda n: _vertex(n, added))
    with p.fix("u") as fixed:
        u = fixed.variable
        valid = p.assume(_vertex(order, u))
        selected = p.assume(_selected(mask, u))
        index = _rewrite(p, p.symm(shape), valid, lambda n: _vertex(n, u))
        fixed.finish(p.apply(_previously_selected_stays_selected, mask, added, number,
                             u, added_index, index, fresh, selected))
    return fixed.result


def _numbering_state(order, adjacency, parents, mask):
    size = length(parents)
    return ((length(mask) == order) & ((lit(0) < size) & _parents_before_children(parents))) & (
        _selected(mask, lit(0)) & (
            _selected_numbers_in_range(order, mask, size) & (
                _numbered_edges_for_selection(order, adjacency, parents, mask) &
                _selected_paths(order, adjacency, mask))))


def _undirected_acyclic(order, adjacency):
    return _symmetric(order, adjacency) & (_irreflexive(order, adjacency) & _acyclic(order, adjacency))


@logos.theorem
def _attach_numbered_vertex(order: Int, adjacency: Seq, parents: Seq, mask: Seq,
                           parent: Int, added: Int):
    number = length(parents)
    new_mask = _replace_entry(mask, added, number)
    new_parents = _append(parents, nth(mask, parent))
    return chain(
        lit(0) < order, _undirected_acyclic(order, adjacency),
        _numbering_state(order, adjacency, parents, mask),
        _vertex(order, parent), _vertex(order, added), _selected(mask, parent),
        ~_selected(mask, added), _edge(order, adjacency, parent, added),
        _numbering_state(order, adjacency, new_parents, new_mask) &
        (_keeps_selected(order, mask, new_mask) & _selected(new_mask, added)))


@_attach_numbered_vertex.proof
def _prove_attach_numbered_vertex(p, order, adjacency, parents, mask, parent, added):
    nonempty = p.assume(lit(0) < order)
    tree = p.assume(_undirected_acyclic(order, adjacency))
    old = p.assume(_numbering_state(order, adjacency, parents, mask))
    parent_vertex = p.assume(_vertex(order, parent))
    added_vertex = p.assume(_vertex(order, added))
    parent_selected = p.assume(_selected(mask, parent))
    fresh = p.assume(~_selected(mask, added))
    attachment = p.assume(_edge(order, adjacency, parent, added))
    shape = old.left().left()
    has_root = old.left().right().left()
    parent_order = old.left().right().right()
    root_selected = old.right().left()
    old_range = old.right().right().left()
    old_edges, old_paths = old.right().right().right().left(), old.right().right().right().right()
    number = length(parents)
    parent_number = nth(mask, parent)
    new_mask = _replace_entry(mask, added, number)
    new_parents = _append(parents, parent_number)
    number_lower = p.linear(lit(0) <= number, using=[has_root])
    number_used = p.linear(lit(-1) < number, using=[has_root])
    added_index = _rewrite(p, p.symm(shape), added_vertex, lambda n: _vertex(n, added))
    preserved_length = p.apply(_numbering_update_keeps_length, mask, added, number,
                               added_index.left(), added_index.right())
    new_shape = p.trans(preserved_length, shape)
    chosen = p.apply(old_range, parent, parent_vertex, parent_selected)
    new_parent_order = p.apply(_append_parent_preserves_order, parents, parent_number,
                               parent_order, chosen)
    new_length = _append_length(p, parents, parent_number)
    new_has_root = p.linear(lit(0) < length(new_parents), using=[has_root, new_length])
    preserves_selection = p.apply(_attachment_keeps_selected, order, mask, added, number,
                                  shape, added_vertex, fresh)
    root_vertex = p.and_intro(p.linear(lit(0) <= 0), nonempty)
    new_root = p.apply(preserves_selection, 0, root_vertex, root_selected)
    new_range = p.apply(_attachment_preserves_number_range, order, mask, added, number,
                        shape, added_vertex, fresh, number_lower, old_range)
    new_range = _rewrite(p, p.symm(new_length), new_range,
                         lambda n: _selected_numbers_in_range(order, new_mask, n))
    new_edges = p.apply(_attachment_preserves_edges, order, adjacency, parents, mask,
                        parent, added, shape, has_root, tree.left(), tree.right().left(),
                        tree.right().right(), old_paths, parent_vertex, added_vertex,
                        parent_selected, fresh, attachment, old_range, old_edges)
    reverse = p.apply(tree.left(), parent, added, parent_vertex, added_vertex, attachment)
    new_paths = p.apply(_attachment_preserves_connectivity, order, adjacency, mask,
                        parent, added, number, shape, old_paths, parent_vertex,
                        added_vertex, parent_selected, fresh, number_used, attachment, reverse)
    numbered = p.apply(_newly_selected_gets_number, mask, added, number, added_index, number_used)
    state = p.and_intro(
        p.and_intro(new_shape, p.and_intro(new_has_root, new_parent_order)),
        p.and_intro(new_root, p.and_intro(new_range, p.and_intro(new_edges, new_paths))))
    return p.and_intro(state, p.and_intro(preserves_selection, numbered))
