"""Apply the ordinary-tree theorem and specialize its edge inequality."""

from pathlib import Path
import sys

import logos
from logos import Int, Seq, chain, exists, length, lit, nth
from logos.domains._simple_paths import (
    _avoids, _distinct_vertices, _extend_simple_path, _simple_path, _singleton_simple_path,
)
from logos.domains.graph_theory import _append, _edge, _path_edges, _path_vertices, _rewrite, _vertex
from logos.domains.tree_coloring import tree_two_coloring

from general_graph_proofs import _finite_index, _measure, _read, _sequence
from logos.sequence import _singleton

ORDER = lit(2)
ROWS = (0, 1, 1, 0)
ADJACENCY = _sequence(ROWS)


def _adjacency_read(p, u, v):
    index = p.ring(lit(u) * ORDER + v == lit(u * 2 + v))
    return _rewrite(p, p.symm(index), _read(p, ROWS, u * 2 + v),
                    lambda i: nth(ADJACENCY, i) == ROWS[u * 2 + v])


def _row(p, variable, bounds, callback):
    return _finite_index(p, variable, 0, 2, bounds.left(), bounds.right(), callback)


def _valid(p, u):
    return p.and_intro(p.linear(lit(0) <= u), p.linear(u < ORDER))


@logos.theorem
def edge_tree_is_symmetric(u: Int, v: Int):
    return chain(_vertex(ORDER, u), _vertex(ORDER, v), _edge(ORDER, ADJACENCY, u, v),
                 _edge(ORDER, ADJACENCY, v, u))


@edge_tree_is_symmetric.proof
def prove_symmetry(p, u, v):
    bounds_u = p.assume(_vertex(ORDER, u))
    bounds_v = p.assume(_vertex(ORDER, v))
    original = p.assume(_edge(ORDER, ADJACENCY, u, v))

    def source(i, u_is_i):
        def target(j, v_is_j):
            if i == j:
                loop = _rewrite(p, u_is_i, original, lambda x: _edge(ORDER, ADJACENCY, x, v))
                loop = _rewrite(p, v_is_j, loop, lambda y: _edge(ORDER, ADJACENCY, lit(i), y))
                return p.ex_falso(p.linear(False, using=[loop, _adjacency_read(p, i, j)]))
            edge = _adjacency_read(p, j, i)
            edge = _rewrite(p, p.symm(v_is_j), edge, lambda x: _edge(ORDER, ADJACENCY, x, lit(i)))
            return _rewrite(p, p.symm(u_is_i), edge, lambda y: _edge(ORDER, ADJACENCY, v, y))

        return _row(p, v, bounds_v, target)

    return _row(p, u, bounds_u, source)


@logos.theorem
def edge_tree_has_no_loop(u: Int):
    return _vertex(ORDER, u) >> ~_edge(ORDER, ADJACENCY, u, u)


@edge_tree_has_no_loop.proof
def prove_no_loop(p, u):
    bounds = p.assume(_vertex(ORDER, u))
    with p.negate() as no_loop:
        def at_vertex(i, u_is_i):
            loop = _rewrite(p, u_is_i, no_loop.assumption,
                            lambda x: _edge(ORDER, ADJACENCY, x, x))
            return p.linear(False, using=[loop, _adjacency_read(p, i, i)])

        no_loop.finish(_row(p, u, bounds, at_vertex))
    return no_loop.result


@logos.theorem
def edge_tree_is_acyclic(path: Seq):
    size = length(path)
    return chain(lit(3) <= size, _path_vertices(ORDER, path), _path_edges(ORDER, ADJACENCY, path),
                 _distinct_vertices(path, size), ~_edge(ORDER, ADJACENCY, nth(path, size - 1), nth(path, 0)))


@edge_tree_is_acyclic.proof
def prove_acyclic(p, path):
    long = p.assume(lit(3) <= length(path))
    vertices = p.assume(_path_vertices(ORDER, path))
    p.assume(_path_edges(ORDER, ADJACENCY, path))
    distinct = p.assume(_distinct_vertices(path, length(path)))
    values = tuple(nth(path, i) for i in range(3))
    lower = tuple(p.linear(lit(0) <= i) for i in range(3))
    upper = tuple(p.linear(lit(i) < length(path), using=[long]) for i in range(3))
    valid = tuple(p.apply(vertices, i, lower[i], upper[i]) for i in range(3))

    def duplicate(i, j, equal):
        unequal = p.apply(distinct, i, j, lower[i], p.linear(lit(i) < j), upper[j])
        return p.ex_falso(p.not_elim(unequal, equal))

    def first(a, eq_a):
        def second(b, eq_b):
            if a == b:
                return duplicate(0, 1, p.trans(eq_a, p.symm(eq_b)))

            def third(c, eq_c):
                return duplicate(0, 2, p.trans(eq_a, p.symm(eq_c))) if a == c else duplicate(
                    1, 2, p.trans(eq_b, p.symm(eq_c)))

            return _row(p, values[2], valid[2], third)

        return _row(p, values[1], valid[1], second)

    return _row(p, values[0], valid[0], first)


@logos.theorem
def different_endpoint_is_absent(u: Int, v: Int):
    return ~(u == v) >> _avoids(_singleton(u), v)


@different_endpoint_is_absent.proof
def prove_endpoint_absent(p, u, v):
    different = p.assume(~(u == v))
    single = _singleton(u)
    with p.fix("i") as fixed:
        i = fixed.variable
        lower = p.assume(lit(0) <= i)
        upper = p.assume(i < length(single))
        before_one = p.linear(i < lit(0) + 1, using=[upper, p.order("seq_singleton_len", u)])
        high = p.order("lt_add_one_le", i, 0, using=[before_one])
        zero = p.order("le_antisymm", i, 0, using=[high, lower])
        entry = _rewrite(p, p.symm(zero), p.order("seq_singleton_at", u),
                         lambda k: nth(single, k) == u)
        fixed.finish(_rewrite(p, p.symm(entry), different, lambda x: ~(x == v)))
    return fixed.result


@logos.theorem
def edge_tree_is_connected(u: Int, v: Int):
    return chain(_vertex(ORDER, u), _vertex(ORDER, v),
                 exists(Seq, lambda path: _simple_path(ORDER, ADJACENCY, path, u, v)))


@edge_tree_is_connected.proof
def prove_connected(p, u, v):
    bounds_u = p.assume(_vertex(ORDER, u))
    bounds_v = p.assume(_vertex(ORDER, v))

    def source(i, u_is_i):
        def target(j, v_is_j):
            a, b = lit(i), lit(j)
            path = _singleton(a)
            simple = p.apply(_singleton_simple_path, ORDER, ADJACENCY, a, _valid(p, a))
            if i != j:
                with p.negate(~(a == b)) as different:
                    different.finish(p.linear(False, using=[different.assumption]))
                absent = p.apply(different_endpoint_is_absent, a, b, different.result)
                simple = p.apply(_extend_simple_path, ORDER, ADJACENCY, path, a, a, b,
                                 simple, _valid(p, b), absent, _adjacency_read(p, i, j))
                path = _append(path, b)
            simple = _rewrite(p, p.symm(u_is_i), simple,
                              lambda x: _simple_path(ORDER, ADJACENCY, path, x, b))
            simple = _rewrite(p, p.symm(v_is_j), simple,
                              lambda y: _simple_path(ORDER, ADJACENCY, path, u, y))
            return p.exists(exists(Seq, lambda path: _simple_path(ORDER, ADJACENCY, path, u, v)),
                            path, simple)

        return _row(p, v, bounds_v, target)

    return _row(p, u, bounds_u, source)


def _different_colors_on_edge(numbering, colors):
    return ~(nth(colors, nth(numbering, 0)) == nth(colors, nth(numbering, 1)))


@logos.theorem
def ordinary_edge_tree_colors():
    return exists(Seq, lambda numbering: exists(Seq, lambda colors:
                  _different_colors_on_edge(numbering, colors)))


@ordinary_edge_tree_colors.proof
def prove_ordinary_edge_tree_colors(p):
    undirected = p.and_intro(p.apply(edge_tree_is_symmetric), p.and_intro(
        p.apply(edge_tree_has_no_loop), p.apply(edge_tree_is_acyclic)))
    expected_length = p.ring(lit(4) == ORDER * ORDER)
    shape = p.trans(_measure(p, ROWS), expected_length)
    general = p.apply(tree_two_coloring, ORDER, ADJACENCY, p.linear(lit(0) < ORDER),
                      shape, undirected, p.apply(edge_tree_is_connected))
    numbering, numbering_witness = p.obtain(general)
    size, size_witness = p.obtain(numbering_witness)
    colors, result = p.obtain(size_witness.right())
    edges = result.right().right()
    distinct = p.apply(edges, 0, 1, _valid(p, lit(0)), _valid(p, lit(1)),
                       _adjacency_read(p, 0, 1))
    inner = p.exists(exists(Seq, lambda colors: _different_colors_on_edge(numbering, colors)),
                     colors, distinct)
    return p.witness(numbering, inner)


if __name__ == "__main__":
    logos.check(ordinary_edge_tree_colors)
    logos.export_proof(ordinary_edge_tree_colors, Path(sys.argv[1]))
    print("The two endpoints have different colors.")
