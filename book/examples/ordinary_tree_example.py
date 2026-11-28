"""Strict application of the ordinary-tree theorem to the one-vertex tree."""

from pathlib import Path
import sys

import logos
from logos import Int, Seq, chain, length, lit, nth
from logos.domains._simple_paths import _simple_path, _singleton_simple_path
from logos.domains.graph_theory import _edge, _linear_eq, _rewrite, _vertex
from logos.domains.tree_coloring import _coloring_witness, tree_two_coloring
from logos.sequence import _singleton

ZERO = lit(0)
ORDER = lit(1)
ADJACENCY = _singleton(0)


def _only_vertex(p, u, valid):
    below_one = p.linear(u < ZERO + 1, using=[valid.right()])
    at_most_zero = p.order("lt_add_one_le", u, 0, using=[below_one])
    return p.order("le_antisymm", u, 0, using=[at_most_zero, valid.left()])


@logos.theorem
def singleton_has_no_edge(u: Int, v: Int):
    return chain(_vertex(ORDER, u), _vertex(ORDER, v), ~_edge(ORDER, ADJACENCY, u, v))


@singleton_has_no_edge.proof
def prove_no_edge(p, u, v):
    valid_u = p.assume(_vertex(ORDER, u))
    valid_v = p.assume(_vertex(ORDER, v))
    with p.negate() as negation:
        at_zero = _rewrite(p, _only_vertex(p, u, valid_u), negation.assumption,
                           lambda x: _edge(ORDER, ADJACENCY, x, v))
        loop = _rewrite(p, _only_vertex(p, v, valid_v), at_zero,
                        lambda y: _edge(ORDER, ADJACENCY, ZERO, y))
        key = p.ring(ZERO * ORDER + ZERO == ZERO)
        loop = _rewrite(p, key, loop, lambda j: nth(ADJACENCY, j) == 1)
        negation.finish(p.linear(False, using=[loop, p.order("seq_singleton_at", 0)]))
    return negation.result


@logos.theorem
def singleton_is_symmetric(u: Int, v: Int):
    return chain(_vertex(ORDER, u), _vertex(ORDER, v), _edge(ORDER, ADJACENCY, u, v),
                 _edge(ORDER, ADJACENCY, v, u))


@singleton_is_symmetric.proof
def prove_symmetry(p, u, v):
    valid_u = p.assume(_vertex(ORDER, u))
    valid_v = p.assume(_vertex(ORDER, v))
    edge = p.assume(_edge(ORDER, ADJACENCY, u, v))
    absent = p.apply(singleton_has_no_edge, u, v, valid_u, valid_v)
    return p.ex_falso(p.not_elim(absent, edge))


@logos.theorem
def singleton_has_no_loop(u: Int):
    return _vertex(ORDER, u) >> ~_edge(ORDER, ADJACENCY, u, u)


@singleton_has_no_loop.proof
def prove_loop_absent(p, u):
    valid = p.assume(_vertex(ORDER, u))
    return p.apply(singleton_has_no_edge, u, u, valid, valid)


@logos.theorem
def singleton_is_acyclic(path: Seq):
    from logos.domains._simple_paths import _acyclic
    # Use one arbitrary path from the definition of acyclicity.
    from logos.kernel import substitute_symbols

    universal = _acyclic(ORDER, ADJACENCY)
    return substitute_symbols(universal.body, {id(universal.var): path})


@singleton_is_acyclic.proof
def prove_acyclic(p, path):
    from logos.domains._simple_paths import _distinct_vertices
    from logos.domains.graph_theory import _path_edges, _path_vertices

    long = p.assume(lit(3) <= length(path))
    vertices = p.assume(_path_vertices(ORDER, path))
    p.assume(_path_edges(ORDER, ADJACENCY, path))
    distinct = p.assume(_distinct_vertices(path, length(path)))
    zero_lower = p.linear(ZERO <= 0)
    zero_upper = p.linear(ZERO < length(path), using=[long])
    one_upper = p.linear(ORDER < length(path), using=[long])
    first = p.apply(vertices, 0, zero_lower, zero_upper)
    second = p.apply(vertices, 1, p.linear(ZERO <= 1), one_upper)
    unequal = p.apply(distinct, 0, 1, zero_lower, p.linear(ZERO < 1), one_upper)
    equal = p.trans(_only_vertex(p, nth(path, 0), first),
                    p.symm(_only_vertex(p, nth(path, 1), second)))
    return p.ex_falso(p.not_elim(unequal, equal))


@logos.theorem
def singleton_is_connected(u: Int, v: Int):
    return chain(_vertex(ORDER, u), _vertex(ORDER, v),
                 logos.exists(Seq, lambda path: _simple_path(ORDER, ADJACENCY, path, u, v)))


@singleton_is_connected.proof
def prove_connected(p, u, v):
    valid_u = p.assume(_vertex(ORDER, u))
    valid_v = p.assume(_vertex(ORDER, v))
    path = _singleton(0)
    initial = p.apply(_singleton_simple_path, ORDER, ADJACENCY, 0,
                      p.and_intro(p.linear(ZERO <= 0), p.linear(ZERO < 1)))
    initial = _rewrite(p, p.symm(_only_vertex(p, u, valid_u)), initial,
                       lambda x: _simple_path(ORDER, ADJACENCY, path, x, ZERO))
    initial = _rewrite(p, p.symm(_only_vertex(p, v, valid_v)), initial,
                       lambda y: _simple_path(ORDER, ADJACENCY, path, u, y))
    return p.witness(path, initial)


@logos.theorem
def singleton_tree_coloring():
    return _coloring_witness(ORDER, ADJACENCY)


@singleton_tree_coloring.proof
def prove_ordinary_example(p):
    square = _linear_eq(p, lit(1), ORDER * ORDER)
    shape = p.trans(p.order("seq_singleton_len", 0), square)
    undirected = p.and_intro(p.apply(singleton_is_symmetric),
                            p.and_intro(p.apply(singleton_has_no_loop),
                                        p.apply(singleton_is_acyclic)))
    return p.apply(tree_two_coloring, ORDER, ADJACENCY, p.linear(ZERO < 1), shape,
                   undirected, p.apply(singleton_is_connected))


if __name__ == "__main__":
    logos.check(singleton_tree_coloring)
    certificate = Path(sys.argv[1])
    logos.export_proof(singleton_tree_coloring, certificate)
    print("The singleton tree admits a proper coloring.")
