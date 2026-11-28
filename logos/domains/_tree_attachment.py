"""Checked facts used when adjoining one vertex to a numbered subtree."""

import logos
from logos import Int, Seq, chain, exists, forall, length, lit, nth
from logos.domains.graph_theory import _edge, _linear_eq, _path_edges, _path_vertices, _rewrite, _vertex
from logos.domains._numbering_update import (
    _numbering_update_reads_new_value, _numbering_update_reads_other_value, _replace_entry,
)
from logos.sequence import _concat, _singleton
from logos.domains._simple_paths import (
    _acyclic, _avoids, _distinct_vertices, _new_vertex_cannot_join_both_ends,
    _selected, _simple_path,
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
