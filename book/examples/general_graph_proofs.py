"""Apply the general certificates to finite data from the graph lesson."""

from functools import cache
from pathlib import Path
import sys

import logos
from logos import Int, chain, length, lit, nth
from logos.domains.graph_theory import (
    _edge, _linear_eq, _member,
    _proper_coloring, _rewrite, _sized_coloring, _vertex,
    color_parent_tree_prefix, path_membership_transport,
)
from logos.domains.graphs import GraphPath
from logos.sequence import _concat, _singleton

from graph_reachability import example_graph, goal_answer, island_answer


def _sequence(values):
    if len(values) == 1:
        return _singleton(values[0])
    split = len(values) // 2
    return _concat(_sequence(values[:split]), _sequence(values[split:]))


def _row_name(kind, values):
    return kind + "_" + "_".join(map(str, values))


@cache
def _length_theorem(values):
    @logos.theorem
    def concrete_length():
        return length(_sequence(values)) == len(values)

    @concrete_length.proof
    def prove_length(p):
        if len(values) == 1:
            return p.order("seq_singleton_len", values[0])
        split = len(values) // 2
        left, right = values[:split], values[split:]
        joined = p.order("seq_concat_len", _sequence(left), _sequence(right))
        joined = p.subst(p.subst(joined, _measure(p, left)), _measure(p, right))
        return p.trans(joined, _linear_eq(p, lit(len(left)) + len(right), lit(len(values))))

    concrete_length.name = _row_name("length", values)
    return concrete_length


def _measure(p, values):
    return p.apply(_length_theorem(values))


@cache
def _read_theorem(values, i):
    @logos.theorem
    def concrete_read():
        return nth(_sequence(values), i) == values[i]

    @concrete_read.proof
    def prove_read(p):
        if len(values) == 1:
            return p.order("seq_singleton_at", values[0])
        split = len(values) // 2
        left, right = values[:split], values[split:]
        head, tail = _sequence(left), _sequence(right)
        if i < split:
            index = lit(i)
            bound = p.linear(index < length(head), using=[_measure(p, left)])
            first = p.order("seq_concat_left_at", head, tail, index,
                            using=[p.and_intro(p.linear(lit(0) <= index), bound)])
            return p.trans(first, _read(p, left, i))
        offset = lit(i - split)
        bound = p.linear(offset < length(tail), using=[_measure(p, right)])
        second = p.order("seq_concat_right_at", head, tail, offset,
                         using=[p.and_intro(p.linear(lit(0) <= offset), bound)])
        index = _linear_eq(p, length(head) + offset, lit(i), _measure(p, left))
        return p.trans(p.subst(second, index), _read(p, right, i - split))

    concrete_read.name = _row_name(f"read_{i}", values)
    return concrete_read


def _read(p, values, i):
    return p.apply(_read_theorem(values, i))


def _finite_index(p, i, low, high, lower, upper, prove_at_index):
    """Split a *concrete instance's* bounded integer premise into rows."""
    if low + 1 == high:
        below_next = p.linear(i < lit(low) + 1, using=[upper])
        at_most = p.order("lt_add_one_le", i, low, using=[below_next])
        exact = p.order("le_antisymm", i, low, using=[at_most, lower])
        return prove_at_index(low, exact)
    with p.cases(p.order("lt_decidable", i, low + 1)) as cases:
        with cases.left() as below:
            cases.finish(_finite_index(p, i, low, low + 1, lower, below, prove_at_index))
        with cases.right() as not_below:
            after = p.order("not_lt_le", i, low + 1, using=[not_below])
            cases.finish(_finite_index(p, i, low + 1, high, after, upper, prove_at_index))
    return cases.result


def path_application(graph, path, members):
    """Prove membership for an actual numbered instance of the general theorem."""
    vertices = graph.vertices
    order = lit(len(vertices))
    subset_rows = tuple(int(u in members) for u in vertices)
    adjacency_rows = tuple(int((u, v) in graph.edges) for u in vertices for v in vertices)
    path_rows = tuple(vertices.index(u) for u in path.vertices)
    subset, adjacency, walk = map(_sequence, (subset_rows, adjacency_rows, path_rows))
    end = lit(len(path_rows) - 1)

    @logos.theorem
    def vertices_of_walk(i: Int):
        return chain(lit(0) <= i, i < length(walk), _vertex(order, nth(walk, i)))

    @vertices_of_walk.proof
    def prove_vertices_of_walk(p, i):
        lower = p.assume(lit(0) <= i)
        bound = p.assume(i < length(walk))
        upper = p.linear(i < len(path_rows), using=[bound, _measure(p, path_rows)])

        def row(index, exact):
            read = _read(p, path_rows, index)
            vertex = nth(walk, index)
            valid = p.and_intro(p.linear(lit(0) <= vertex, using=[read]),
                                p.linear(vertex < order, using=[read]))
            return _rewrite(p, p.symm(exact), valid, lambda index: _vertex(order, nth(walk, index)))

        return _finite_index(p, i, 0, len(path_rows), lower, upper, row)

    @logos.theorem
    def edges_of_walk(i: Int):
        return chain(lit(0) <= i, i + 1 < length(walk),
                     _edge(order, adjacency, nth(walk, i), nth(walk, i + 1)))

    @edges_of_walk.proof
    def prove_edges_of_walk(p, i):
        lower = p.assume(lit(0) <= i)
        bound = p.assume(i + 1 < length(walk))
        upper = p.linear(i < len(path_rows) - 1, using=[bound, _measure(p, path_rows)])
        if len(path_rows) == 1:
            return p.ex_falso(p.linear(False, using=[lower, upper]))

        def row(index, exact):
            u, v = path_rows[index:index + 2]
            flat = p.ring(lit(u) * order + v == lit(u * len(vertices) + v))
            read = _read(p, adjacency_rows, u * len(vertices) + v)
            edge = _rewrite(p, p.symm(flat), read, lambda key: nth(adjacency, key) == 1)
            edge = _rewrite(p, p.symm(_read(p, path_rows, index)), edge,
                            lambda x: _edge(order, adjacency, x, lit(v)))
            next_index = _linear_eq(p, lit(index) + 1, lit(index + 1))
            next_read = _rewrite(p, p.symm(next_index), _read(p, path_rows, index + 1),
                                 lambda j: nth(walk, j) == v)
            edge = _rewrite(p, p.symm(next_read), edge,
                            lambda y: _edge(order, adjacency, nth(walk, index), y))
            return _rewrite(p, p.symm(exact), edge, lambda k:
                            _edge(order, adjacency, nth(walk, k), nth(walk, k + 1)))

        return _finite_index(p, i, 0, len(path_rows) - 1, lower, upper, row)

    @logos.theorem
    def given_subset_is_closed(u: Int, v: Int):
        return chain(_vertex(order, u), _vertex(order, v), _edge(order, adjacency, u, v),
                     _member(subset, u), _member(subset, v))

    @given_subset_is_closed.proof
    def prove_given_subset_is_closed(p, u, v):
        from_vertex = p.assume(_vertex(order, u))
        to_vertex = p.assume(_vertex(order, v))
        edge = p.assume(_edge(order, adjacency, u, v))
        member = p.assume(_member(subset, u))

        def target_row(target, target_exact):
            if subset_rows[target]:
                return _rewrite(p, p.symm(target_exact), _read(p, subset_rows, target),
                                lambda v: _member(subset, v))

            def source_row(source, source_exact):
                if not subset_rows[source]:
                    premise = _rewrite(p, source_exact, member, lambda u: _member(subset, u))
                    value = _read(p, subset_rows, source)
                else:
                    premise = _rewrite(p, source_exact, edge, lambda u: _edge(order, adjacency, u, v))
                    premise = _rewrite(p, target_exact, premise,
                                       lambda v: _edge(order, adjacency, lit(source), v))
                    key = source * len(vertices) + target
                    flat = p.ring(lit(source) * order + target == lit(key))
                    premise = p.subst(premise, flat)
                    value = _read(p, adjacency_rows, key)
                return p.ex_falso(p.linear(False, using=[premise, value]))

            return _finite_index(p, u, 0, len(vertices), from_vertex.left(), from_vertex.right(), source_row)

        return _finite_index(p, v, 0, len(vertices), to_vertex.left(), to_vertex.right(), target_row)

    @logos.theorem
    def fixture_path_membership():
        return _member(subset, nth(walk, end))

    @fixture_path_membership.proof
    def prove_fixture_path_membership(p):
        shape = p.trans(_measure(p, adjacency_rows), p.ring(lit(len(adjacency_rows)) == order * order))
        subset_size = _measure(p, subset_rows)
        walk_size = _measure(p, path_rows)
        first_member = _rewrite(p, p.symm(_read(p, path_rows, 0)), _read(p, subset_rows, path_rows[0]),
                                lambda u: _member(subset, u))
        return p.apply(path_membership_transport, order, adjacency, subset, walk, end, shape,
                       subset_size, p.linear(lit(0) < length(walk), using=[walk_size]),
                       p.apply(vertices_of_walk), p.apply(edges_of_walk),
                       p.apply(given_subset_is_closed), first_member,
                       p.order("lt_irrefl", 0) if len(path_rows) == 1 else
                       p.not_lt_of_lt(lit(0), end, p.linear(lit(0) < end)),
                       p.linear(end < length(walk), using=[walk_size]))

    return fixture_path_membership


def tree_application(values):
    """Apply the general theorem and construct the same coloring in Python."""
    parents = _sequence(values)
    size = lit(len(values))

    @logos.theorem
    def given_parents_precede_children(j: Int):
        return chain(lit(0) < j, j < length(parents),
                     (lit(0) <= nth(parents, j)) & (nth(parents, j) < j))

    @given_parents_precede_children.proof
    def prove_parent_order(p, j):
        positive = p.assume(lit(0) < j)
        bound = p.assume(j < length(parents))
        successor = p.linear(-j < lit(-1) + 1, using=[positive])
        negative = p.order("lt_add_one_le", -j, lit(-1), using=[successor])
        lower = p.linear(lit(1) <= j, using=[negative])
        upper = p.linear(j < size, using=[bound, _measure(p, values)])
        if len(values) == 1:
            return p.ex_falso(p.linear(False, using=[lower, upper]))

        def row(index, exact):
            read = _read(p, values, index)
            x = nth(parents, index)
            valid = p.and_intro(p.linear(lit(0) <= x, using=[read]),
                                p.linear(x < index, using=[read]))
            return _rewrite(p, p.symm(exact), valid, lambda j:
                            (lit(0) <= nth(parents, j)) & (nth(parents, j) < j))

        return _finite_index(p, j, 1, len(values), lower, upper, row)

    witness = [0]
    for parent in values[1:]:
        witness.append(1 - witness[parent])
    witness = tuple(witness)
    colors = _sequence(witness)

    @logos.theorem
    def fixture_color_bits(j: Int):
        x = nth(colors, j)
        return chain(lit(0) <= j, j < size, (lit(0) <= x) & (x <= 1))

    @fixture_color_bits.proof
    def prove_fixture_color_bits(p, j):
        lower = p.assume(lit(0) <= j)
        upper = p.assume(j < size)

        def row(index, exact):
            x = nth(colors, index)
            read = _read(p, witness, index)
            bit = p.and_intro(p.linear(lit(0) <= x, using=[read]),
                              p.linear(x <= 1, using=[read]))
            return _rewrite(p, p.symm(exact), bit,
                            lambda j: (lit(0) <= nth(colors, j)) & (nth(colors, j) <= 1))

        return _finite_index(p, j, 0, len(values), lower, upper, row)

    @logos.theorem
    def fixture_edge_colors(j: Int):
        return chain(lit(0) < j, j < size, ~(nth(colors, j) == nth(colors, nth(parents, j))))

    @fixture_edge_colors.proof
    def prove_fixture_edge_colors(p, j):
        positive = p.assume(lit(0) < j)
        upper = p.assume(j < size)
        successor = p.linear(-j < lit(-1) + 1, using=[positive])
        below_minus_one = p.order("lt_add_one_le", -j, lit(-1), using=[successor])
        lower = p.linear(lit(1) <= j, using=[below_minus_one])
        if len(values) == 1:
            return p.ex_falso(p.linear(False, using=[lower, upper]))

        with p.negate() as negate:
            def row(index, exact):
                equal = _rewrite(p, exact, negate.assumption,
                                 lambda j: nth(colors, j) == nth(colors, nth(parents, j)))
                equal = _rewrite(p, _read(p, values, index), equal,
                                 lambda parent: nth(colors, index) == nth(colors, parent))
                return p.linear(False, using=[equal, _read(p, witness, index),
                                              _read(p, witness, values[index])])

            negate.finish(_finite_index(p, j, 1, len(values), lower, upper, row))
        return negate.result

    @logos.theorem
    def fixture_parent_tree_coloring():
        return _sized_coloring(parents, size) & _proper_coloring(parents, size, colors)

    @fixture_parent_tree_coloring.proof
    def prove_fixture_coloring(p):
        existence = p.apply(color_parent_tree_prefix, parents, size,
                            p.apply(given_parents_precede_children),
                            p.order("lt_irrefl", 1) if len(values) == 1 else
                            p.not_lt_of_lt(lit(1), size, p.linear(lit(1) < size)),
                            p.linear(size <= length(parents), using=[_measure(p, values)]))
        actual = p.and_intro(_measure(p, witness),
                             p.and_intro(p.apply(fixture_color_bits), p.apply(fixture_edge_colors)))
        return p.and_intro(existence, actual)

    return witness, fixture_parent_tree_coloring


def main(output):
    graph = example_graph()
    path = goal_answer(graph).path
    members = island_answer(graph).separator
    theorem = path_application(graph, path, members)
    singleton = path_application(graph, GraphPath((path.vertices[0],)), members)
    witness, tree = tree_application((0, 0, 0, 1))
    print("Parent tree colors:", witness)
    for proof, name in ((theorem, "path-fixture"), (singleton, "path-singleton"), (tree, "tree-fixture")):
        logos.check(proof)
        logos.export_proof(proof, output / f"{name}.logos")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
