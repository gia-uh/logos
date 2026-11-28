"""General theorems about graphs presented by sequences of integers."""

import logos
from logos import Int, Seq, chain, forall, length, lit, nth


def _edge(order, adjacency, u, v):
    return nth(adjacency, u * order + v) == 1


def _member(subset, u):
    return nth(subset, u) == 1


def _vertex(order, u):
    return (lit(0) <= u) & (u < order)


def _path_vertices(order, path):
    return forall(Int, lambda i: (lit(0) <= i) >> (
        (i < length(path)) >> _vertex(order, nth(path, i))))


def _path_edges(order, adjacency, path):
    return forall(Int, lambda i: (lit(0) <= i) >> (
        (i + 1 < length(path)) >> _edge(order, adjacency, nth(path, i), nth(path, i + 1))))


def _closed(order, adjacency, subset):
    return forall(Int, Int, lambda u, v: chain(
        _vertex(order, u), _vertex(order, v), _edge(order, adjacency, u, v),
        _member(subset, u), _member(subset, v)))


@logos.theorem
def path_membership_transport(order: Int, adjacency: Seq, subset: Seq, path: Seq, end: Int):
    """A path prefix starting in an edge-closed subset ends in that subset."""
    return chain(
        length(adjacency) == order * order,
        length(subset) == order,
        lit(0) < length(path),
        _path_vertices(order, path),
        _path_edges(order, adjacency, path),
        _closed(order, adjacency, subset),
        _member(subset, nth(path, 0)),
        ~(end < 0),
        end < length(path),
        _member(subset, nth(path, end)),
    )


@path_membership_transport.proof
def prove_path_membership_transport(p, order, adjacency, subset, path, end):
    p.assume(length(adjacency) == order * order)
    p.assume(length(subset) == order)
    p.assume(lit(0) < length(path))
    vertices = p.assume(_path_vertices(order, path))
    edges = p.assume(_path_edges(order, adjacency, path))
    closed = p.assume(_closed(order, adjacency, subset))
    start = p.assume(_member(subset, nth(path, 0)))
    nonnegative = p.assume(~(end < 0))

    # The induction index counts edges in a prefix of the given path.
    with p.induction(end, nonnegative=nonnegative) as induction:
        with induction.base() as base:
            p.assume(lit(0) < length(path))
            base.finish(start)
        with induction.step() as step:
            k = step.variable
            next_in_path = p.assume(k + 1 < length(path))
            here_in_path = p.linear(k < length(path), using=[next_in_path])
            k_nonnegative = p.order("not_lt_le", k, 0, using=[step.nonnegative])
            next_nonnegative = p.linear(lit(0) <= k + 1, using=[k_nonnegative])
            here = p.apply(vertices, k, k_nonnegative, here_in_path)
            there = p.apply(vertices, k + 1, next_nonnegative, next_in_path)
            edge = p.apply(edges, k, k_nonnegative, next_in_path)
            member = p.apply(step.hypothesis, here_in_path)
            step.finish(p.apply(closed, nth(path, k), nth(path, k + 1),
                                here, there, edge, member))
    return induction.result
