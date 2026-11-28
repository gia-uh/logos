"""Finite simple paths used in the tree representation argument."""

import logos
from logos import Int, Seq, chain, exists, forall, length, lit, nth
from logos.domains.graph_theory import (
    _append, _edge, _last_index, _linear_eq, _path_edges, _path_vertices,
    _read_last, _read_old, _rewrite, _vertex,
)
from logos.sequence import _singleton


def _distinct_vertices(path, size):
    return forall(Int, Int, lambda i, j: chain(
        lit(0) <= i, i < j, j < size, ~(nth(path, i) == nth(path, j))))


def _avoids(path, v):
    return forall(Int, lambda i: chain(
        lit(0) <= i, i < length(path), ~(nth(path, i) == v)))


def _append_length(p, path, v):
    expanded = p.order("seq_concat_len", path, _singleton(v))
    return p.subst(expanded, p.order("seq_singleton_len", v))


@logos.theorem
def _extend_distinct_vertices(path: Seq, v: Int):
    """Adjoining a vertex absent from a simple path preserves distinctness."""
    size = length(path)
    return chain(_distinct_vertices(path, size), _avoids(path, v),
                 _distinct_vertices(_append(path, v), size + 1))


@_extend_distinct_vertices.proof
def _prove_extend_distinct_vertices(p, path, v):
    size = length(path)
    distinct = p.assume(_distinct_vertices(path, size))
    fresh = p.assume(_avoids(path, v))
    with p.fix("i") as first:
        i = first.variable
        with p.fix("j") as second:
            j = second.variable
            lower = p.assume(lit(0) <= i)
            ordered = p.assume(i < j)
            upper = p.assume(j < size + 1)
            at_most_last = p.order("lt_add_one_le", j, size, using=[upper])
            first_in_old = p.linear(i < size, using=[ordered, at_most_last])
            old_first = _read_old(p, path, v, i, lower, first_in_old)
            grown_i = nth(_append(path, v), i)
            with p.cases(p.order("lt_decidable", j, size)) as cases:
                with cases.left() as before:
                    # Both indices refer to positions already in the path.
                    j_nonnegative = p.linear(lit(0) <= j, using=[lower, ordered])
                    old_second = _read_old(p, path, v, j, j_nonnegative, before)
                    different = p.apply(distinct, i, j, lower, ordered, before)
                    different = _rewrite(p, p.symm(old_first), different,
                                         lambda x: ~(x == nth(path, j)))
                    cases.finish(_rewrite(p, p.symm(old_second), different,
                                          lambda x: ~(grown_i == x)))
                with cases.right() as not_before:
                    # The last vertex is the newly appended vertex.
                    last = _last_index(p, j, size, not_before, upper)
                    new_second = _rewrite(p, p.symm(last), _read_last(p, path, v),
                                          lambda k: nth(_append(path, v), k) == v)
                    different = p.apply(fresh, i, lower, first_in_old)
                    different = _rewrite(p, p.symm(old_first), different, lambda x: ~(x == v))
                    cases.finish(_rewrite(p, p.symm(new_second), different,
                                          lambda x: ~(grown_i == x)))
            second.finish(cases.result)
        first.finish(second.result)
    return first.result


@logos.theorem
def _extend_path_vertices(order: Int, path: Seq, v: Int):
    return chain(_path_vertices(order, path), _vertex(order, v),
                 _path_vertices(order, _append(path, v)))


@_extend_path_vertices.proof
def _prove_extend_path_vertices(p, order, path, v):
    existing = p.assume(_path_vertices(order, path))
    new_vertex = p.assume(_vertex(order, v))
    grown = _append(path, v)
    size = length(path)
    with p.fix("i") as fixed:
        i = fixed.variable
        lower = p.assume(lit(0) <= i)
        upper = p.assume(i < length(grown))
        before_end = p.subst(upper, _append_length(p, path, v))
        with p.cases(p.order("lt_decidable", i, size)) as cases:
            with cases.left() as before:
                old = _read_old(p, path, v, i, lower, before)
                vertex = p.apply(existing, i, lower, before)
                cases.finish(_rewrite(p, p.symm(old), vertex, lambda x: _vertex(order, x)))
            with cases.right() as not_before:
                last = _last_index(p, i, size, not_before, before_end)
                read = _rewrite(p, p.symm(last), _read_last(p, path, v),
                                lambda k: nth(grown, k) == v)
                cases.finish(_rewrite(p, p.symm(read), new_vertex, lambda x: _vertex(order, x)))
        fixed.finish(cases.result)
    return fixed.result


@logos.theorem
def _extend_path_edges(order: Int, adjacency: Seq, path: Seq, v: Int):
    return chain(_path_edges(order, adjacency, path),
                 _edge(order, adjacency, nth(path, length(path) - 1), v),
                 _path_edges(order, adjacency, _append(path, v)))


@_extend_path_edges.proof
def _prove_extend_path_edges(p, order, adjacency, path, v):
    existing = p.assume(_path_edges(order, adjacency, path))
    added = p.assume(_edge(order, adjacency, nth(path, length(path) - 1), v))
    grown = _append(path, v)
    size = length(path)
    with p.fix("i") as fixed:
        i = fixed.variable
        lower = p.assume(lit(0) <= i)
        upper = p.assume(i + 1 < length(grown))
        old_limit = p.subst(upper, _append_length(p, path, v))
        first_before = p.linear(i < size, using=[old_limit])
        first = _read_old(p, path, v, i, lower, first_before)
        with p.cases(p.order("lt_decidable", i + 1, size)) as cases:
            with cases.left() as before:
                second_nonnegative = p.linear(lit(0) <= i + 1, using=[lower])
                second = _read_old(p, path, v, i + 1, second_nonnegative, before)
                edge = p.apply(existing, i, lower, before)
                edge = _rewrite(p, p.symm(first), edge,
                                lambda u: _edge(order, adjacency, u, nth(path, i + 1)))
                cases.finish(_rewrite(p, p.symm(second), edge,
                                      lambda w: _edge(order, adjacency, nth(grown, i), w)))
            with cases.right() as not_before:
                last = _last_index(p, i + 1, size, not_before, old_limit)
                previous_index = _linear_eq(p, size - 1, i, last)
                edge = _rewrite(p, previous_index, added,
                                lambda j: _edge(order, adjacency, nth(path, j), v))
                edge = _rewrite(p, p.symm(first), edge,
                                lambda u: _edge(order, adjacency, u, v))
                second = _rewrite(p, p.symm(last), _read_last(p, path, v),
                                  lambda j: nth(grown, j) == v)
                cases.finish(_rewrite(p, p.symm(second), edge,
                                      lambda w: _edge(order, adjacency, nth(grown, i), w)))
        fixed.finish(cases.result)
    return fixed.result


def _acyclic(order, adjacency):
    def no_closing_edge(path):
        size = length(path)
        return chain(lit(3) <= size, _path_vertices(order, path),
                     _path_edges(order, adjacency, path), _distinct_vertices(path, size),
                     ~_edge(order, adjacency, nth(path, size - 1), nth(path, 0)))

    return forall(Seq, no_closing_edge)


@logos.theorem
def _new_vertex_cannot_join_both_ends(order: Int, adjacency: Seq, path: Seq, v: Int):
    """A fresh vertex joined to both ends of a simple path would form a cycle."""
    size = length(path)
    return chain(_acyclic(order, adjacency), lit(2) <= size, _path_vertices(order, path),
                 _path_edges(order, adjacency, path), _distinct_vertices(path, size),
                 _vertex(order, v), _avoids(path, v),
                 _edge(order, adjacency, nth(path, size - 1), v),
                 _edge(order, adjacency, v, nth(path, 0)), lit(False))


@_new_vertex_cannot_join_both_ends.proof
def _prove_new_vertex_cannot_join_both_ends(p, order, adjacency, path, v):
    acyclic = p.assume(_acyclic(order, adjacency))
    size = length(path)
    long = p.assume(lit(2) <= size)
    vertices = p.assume(_path_vertices(order, path))
    edges = p.assume(_path_edges(order, adjacency, path))
    distinct = p.assume(_distinct_vertices(path, size))
    new_vertex = p.assume(_vertex(order, v))
    fresh = p.assume(_avoids(path, v))
    extend = p.assume(_edge(order, adjacency, nth(path, size - 1), v))
    closes = p.assume(_edge(order, adjacency, v, nth(path, 0)))

    grown = _append(path, v)
    grown_vertices = p.apply(_extend_path_vertices, order, path, v, vertices, new_vertex)
    grown_edges = p.apply(_extend_path_edges, order, adjacency, path, v, edges, extend)
    grown_distinct = p.apply(_extend_distinct_vertices, path, v, distinct, fresh)
    grown_size = _append_length(p, path, v)
    grown_distinct = _rewrite(p, p.symm(grown_size), grown_distinct,
                              lambda n: _distinct_vertices(grown, n))
    long_enough = p.linear(lit(3) <= length(grown), using=[long, grown_size])
    no_cycle = p.apply(acyclic, grown, long_enough, grown_vertices, grown_edges, grown_distinct)

    first_before = p.linear(lit(0) < size, using=[long])
    first = _read_old(p, path, v, lit(0), p.linear(lit(0) <= 0), first_before)
    last_index = _linear_eq(p, size, length(grown) - 1, grown_size)
    last = _rewrite(p, last_index, _read_last(p, path, v), lambda i: nth(grown, i) == v)
    closes = _rewrite(p, p.symm(first), closes, lambda u: _edge(order, adjacency, v, u))
    closes = _rewrite(p, p.symm(last), closes,
                      lambda u: _edge(order, adjacency, u, nth(grown, 0)))
    return p.not_elim(no_cycle, closes)


def _selected(mask, u):
    return lit(-1) < nth(mask, u)


def _outside_on_path(path, mask, k):
    return (k < length(path)) & ~_selected(mask, nth(path, k))


@logos.theorem
def _first_crossing_edge(order: Int, adjacency: Seq, path: Seq, mask: Seq):
    """A finite path from a selected vertex to an unselected one crosses the cut."""
    return chain(
        lit(0) < length(path), _path_edges(order, adjacency, path),
        _selected(mask, nth(path, 0)), ~_selected(mask, nth(path, length(path) - 1)),
        exists(Int, lambda k: (lit(0) < k) & (k < length(path)) &
               (_selected(mask, nth(path, k - 1)) & ~_selected(mask, nth(path, k)) &
                _edge(order, adjacency, nth(path, k - 1), nth(path, k)))))


@_first_crossing_edge.proof
def _prove_first_crossing_edge(p, order, adjacency, path, mask):
    size = length(path)
    nonempty = p.assume(lit(0) < size)
    edges = p.assume(_path_edges(order, adjacency, path))
    start = p.assume(_selected(mask, nth(path, 0)))
    end = p.assume(~_selected(mask, nth(path, size - 1)))

    one_le_size = p.order("lt_succ_le", 0, size, using=[nonempty])
    with p.negate(~(size - 1 < 0)) as last_nonnegative:
        last_nonnegative.finish(p.linear(False, using=[one_le_size, last_nonnegative.assumption]))
    last_inside = p.linear(size - 1 < size)
    outside_exists = p.exists(
        exists(Int, lambda i: ~(i < 0) & _outside_on_path(path, mask, i)),
        size - 1, p.and_intro(last_nonnegative.result, p.and_intro(last_inside, end)))

    k, first = p.obtain(p.least(0, outside_exists))
    nonnegative = p.order("not_lt_le", k, 0, using=[first.left().left()])
    bound = first.left().right().left()
    outside = first.left().right().right()

    with p.contradict(lit(0) < k) as positive:
        nonpositive = p.order("not_lt_le", 0, k, using=[positive.assumption])
        zero = p.order("le_antisymm", k, 0, using=[nonpositive, nonnegative])
        outside_at_zero = _rewrite(p, zero, outside, lambda i: ~_selected(mask, nth(path, i)))
        positive.finish(p.not_elim(outside_at_zero, start))

    one_le_k = p.order("lt_succ_le", 0, k, using=[positive.result])
    previous_nonnegative = p.linear(lit(0) <= k - 1, using=[one_le_k])
    previous_bound = p.linear(k - 1 < k)
    with p.negate(~(k - 1 < 0)) as previous_not_negative:
        previous_not_negative.finish(p.linear(False, using=[
            previous_nonnegative, previous_not_negative.assumption]))
    previous_inside = p.linear(k - 1 < size, using=[bound])
    not_outside = p.apply(first.right(), k - 1,
                          p.and_intro(previous_not_negative.result, previous_bound))
    selected = _selected(mask, nth(path, k - 1))
    with p.contradict(selected) as previous:
        previous.finish(p.not_elim(not_outside, p.and_intro(previous_inside, previous.assumption)))

    successor = _linear_eq(p, k, (k - 1) + 1)
    next_inside = _rewrite(p, successor, bound, lambda i: i < size)
    edge = p.apply(edges, k - 1, previous_nonnegative, next_inside)
    edge = _rewrite(p, p.symm(successor), edge,
                    lambda i: _edge(order, adjacency, nth(path, k - 1), nth(path, i)))
    return p.witness(k, p.and_intro(p.and_intro(positive.result, bound),
                                    p.and_intro(p.and_intro(previous.result, outside), edge)))


def _simple_path(order, adjacency, path, u, v):
    size = length(path)
    return ((lit(0) < size) & ((nth(path, 0) == u) & (nth(path, size - 1) == v)) &
            (_path_vertices(order, path) & (_path_edges(order, adjacency, path) &
                                            _distinct_vertices(path, size))))


def _connected(order, adjacency):
    return forall(Int, Int, lambda u, v: chain(
        _vertex(order, u), _vertex(order, v),
        exists(Seq, lambda path: _simple_path(order, adjacency, path, u, v))))


def _crossing(order, adjacency, mask, a, b):
    return (_selected(mask, a) & ~_selected(mask, b)) & _edge(order, adjacency, a, b)


@logos.theorem
def _connected_cut(order: Int, adjacency: Seq, mask: Seq, u: Int, v: Int):
    """A path supplied by connectedness witnesses a cut-crossing edge."""
    return chain(
        _connected(order, adjacency), _vertex(order, u), _vertex(order, v),
        _selected(mask, u), ~_selected(mask, v),
        exists(Int, lambda a: exists(Int, lambda b: _crossing(order, adjacency, mask, a, b))))



@_connected_cut.proof
def _prove_connected_cut(p, order, adjacency, mask, u, v):
    connected = p.assume(_connected(order, adjacency))
    has_u = p.assume(_vertex(order, u))
    has_v = p.assume(_vertex(order, v))
    inside = p.assume(_selected(mask, u))
    outside = p.assume(~_selected(mask, v))
    path, simple = p.obtain(p.apply(connected, u, v, has_u, has_v))
    nonempty = simple.left().left()
    endpoints = simple.left().right()
    edges = simple.right().right().left()
    inside = _rewrite(p, p.symm(endpoints.left()), inside, lambda a: _selected(mask, a))
    outside = _rewrite(p, p.symm(endpoints.right()), outside, lambda b: ~_selected(mask, b))
    k, crossing = p.obtain(p.apply(_first_crossing_edge, order, adjacency, path, mask,
                                   nonempty, edges, inside, outside))
    a, b = nth(path, k - 1), nth(path, k)
    right = p.exists(exists(Int, lambda b: _crossing(order, adjacency, mask, a, b)),
                     b, crossing.right())
    return p.witness(a, right)


@logos.theorem
def _singleton_vertices(order: Int, u: Int):
    return _vertex(order, u) >> _path_vertices(order, _singleton(u))


@_singleton_vertices.proof
def _prove_singleton_vertices(p, order, u):
    vertex = p.assume(_vertex(order, u))
    singleton = _singleton(u)
    length_one = p.order("seq_singleton_len", u)
    with p.fix("i") as fixed:
        i = fixed.variable
        lower = p.assume(lit(0) <= i)
        upper = p.assume(i < length(singleton))
        before_one = p.linear(i < lit(0) + 1, using=[upper, length_one])
        at_most_zero = p.order("lt_add_one_le", i, 0, using=[before_one])
        zero = p.order("le_antisymm", i, 0, using=[at_most_zero, lower])
        reads_u = _rewrite(p, p.symm(zero), p.order("seq_singleton_at", u),
                           lambda k: nth(singleton, k) == u)
        fixed.finish(_rewrite(p, p.symm(reads_u), vertex, lambda k: _vertex(order, k)))
    return fixed.result


@logos.theorem
def _singleton_edges(order: Int, adjacency: Seq, u: Int, i: Int):
    path = _singleton(u)
    return chain(lit(0) <= i, i + 1 < length(path),
                 _edge(order, adjacency, nth(path, i), nth(path, i + 1)))


@_singleton_edges.proof
def _prove_singleton_edges(p, order, adjacency, u, i):
    lower = p.assume(lit(0) <= i)
    upper = p.assume(i + 1 < length(_singleton(u)))
    length_one = p.order("seq_singleton_len", u)
    return p.ex_falso(p.linear(False, using=[lower, upper, length_one]))


@logos.theorem
def _singleton_distinct(u: Int, i: Int, j: Int):
    path = _singleton(u)
    return chain(lit(0) <= i, i < j, j < length(path), ~(nth(path, i) == nth(path, j)))


@_singleton_distinct.proof
def _prove_singleton_distinct(p, u, i, j):
    lower = p.assume(lit(0) <= i)
    order = p.assume(i < j)
    upper = p.assume(j < length(_singleton(u)))
    i_succ = p.order("lt_succ_le", i, j, using=[order])
    length_one = p.order("seq_singleton_len", u)
    return p.ex_falso(p.linear(False, using=[lower, i_succ, upper, length_one]))


@logos.theorem
def _singleton_simple_path(order: Int, adjacency: Seq, u: Int):
    return _vertex(order, u) >> _simple_path(order, adjacency, _singleton(u), u, u)


@_singleton_simple_path.proof
def _prove_singleton_simple_path(p, order, adjacency, u):
    vertex = p.assume(_vertex(order, u))
    path = _singleton(u)
    length_one = p.order("seq_singleton_len", u)
    nonempty = p.linear(lit(0) < length(path), using=[length_one])
    first = p.order("seq_singleton_at", u)
    last_index = _linear_eq(p, lit(0), length(path) - 1, length_one)
    last = _rewrite(p, last_index, first, lambda i: nth(path, i) == u)
    valid = p.apply(_singleton_vertices, order, u, vertex)
    edges = p.apply(_singleton_edges, order, adjacency, u)
    distinct = p.apply(_singleton_distinct, u)
    return p.and_intro(p.and_intro(nonempty, p.and_intro(first, last)),
                       p.and_intro(valid, p.and_intro(edges, distinct)))


@logos.theorem
def _extend_simple_path(order: Int, adjacency: Seq, path: Seq, u: Int, v: Int, w: Int):
    return chain(_simple_path(order, adjacency, path, u, v), _vertex(order, w),
                 _avoids(path, w), _edge(order, adjacency, v, w),
                 _simple_path(order, adjacency, _append(path, w), u, w))


@_extend_simple_path.proof
def _prove_extend_simple_path(p, order, adjacency, path, u, v, w):
    old = p.assume(_simple_path(order, adjacency, path, u, v))
    vertex = p.assume(_vertex(order, w))
    fresh = p.assume(_avoids(path, w))
    edge = p.assume(_edge(order, adjacency, v, w))
    size = length(path)
    grown = _append(path, w)
    old_endpoints = old.left().right()
    nonempty = old.left().left()
    grown_size = _append_length(p, path, w)
    grown_nonempty = p.linear(lit(0) < length(grown), using=[nonempty, grown_size])
    first = _read_old(p, path, w, lit(0), p.linear(lit(0) <= 0), nonempty)
    first = p.trans(first, old_endpoints.left())
    index = _linear_eq(p, size, length(grown) - 1, grown_size)
    last = _rewrite(p, index, _read_last(p, path, w), lambda j: nth(grown, j) == w)
    new_vertices = p.apply(_extend_path_vertices, order, path, w, old.right().left(), vertex)
    edge = _rewrite(p, p.symm(old_endpoints.right()), edge,
                    lambda x: _edge(order, adjacency, x, w))
    new_edges = p.apply(_extend_path_edges, order, adjacency, path, w, old.right().right().left(), edge)
    distinct = p.apply(_extend_distinct_vertices, path, w, old.right().right().right(), fresh)
    distinct = _rewrite(p, p.symm(grown_size), distinct, lambda n: _distinct_vertices(grown, n))
    return p.and_intro(p.and_intro(grown_nonempty, p.and_intro(first, last)),
                       p.and_intro(new_vertices, p.and_intro(new_edges, distinct)))
