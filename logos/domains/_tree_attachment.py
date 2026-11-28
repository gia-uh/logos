"""Checked facts used when adjoining one vertex to a numbered subtree."""

import logos
from logos import Int, Seq, chain, exists, forall, length, lit, nth
from logos.domains.graph_theory import _edge, _linear_eq, _rewrite, _vertex
from logos.domains._numbering_update import (
    _numbering_update_reads_other_value, _replace_entry,
)
from logos.sequence import _concat, _singleton
from logos.domains._simple_paths import (
    _acyclic, _avoids, _new_vertex_cannot_join_both_ends, _selected, _simple_path,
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
    return _rewrite(p, p.symm(unchanged), selected, lambda value: lit(0) < value)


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
