"""Checked two-coloring for ordinary nonempty finite simple undirected trees."""

import logos
from logos import Int, Seq, chain, exists, length, lit
from logos.domains.graph_theory import (
    _coloring_with_numbering, _edge, _numbered_edges, _numbered_vertices,
    _parents_before_children, _vertex, color_graph_with_parent_numbering,
)
from logos.domains._simple_paths import _connected
from logos.domains._tree_attachment import (
    _numbered_edges_for_selection, _selected_numbers_in_range, _undirected_acyclic,
)
from logos.domains._tree_numbering import _number_vertex_prefix, _selected_prefix


@logos.theorem
def _all_numbered_vertices(order: Int, mask: Seq, cap: Int):
    return chain(_selected_prefix(mask, order), _selected_numbers_in_range(order, mask, cap),
                 _numbered_vertices(order, mask, cap))


@_all_numbered_vertices.proof
def _prove_all_numbered_vertices(p, order, mask, cap):
    all_selected = p.assume(_selected_prefix(mask, order))
    bounded = p.assume(_selected_numbers_in_range(order, mask, cap))
    with p.fix("u") as fixed:
        u = fixed.variable
        valid = p.assume(_vertex(order, u))
        selected = p.apply(all_selected, u, valid)
        fixed.finish(p.apply(bounded, u, valid, selected))
    return fixed.result


@logos.theorem
def _all_numbered_edges(order: Int, adjacency: Seq, parents: Seq, mask: Seq):
    return chain(_selected_prefix(mask, order),
                 _numbered_edges_for_selection(order, adjacency, parents, mask),
                 _numbered_edges(order, adjacency, parents, mask))


@_all_numbered_edges.proof
def _prove_all_numbered_edges(p, order, adjacency, parents, mask):
    all_selected = p.assume(_selected_prefix(mask, order))
    numbered = p.assume(_numbered_edges_for_selection(order, adjacency, parents, mask))
    with p.fix("u") as source:
        u = source.variable
        with p.fix("v") as target:
            v = target.variable
            valid_u = p.assume(_vertex(order, u))
            valid_v = p.assume(_vertex(order, v))
            edge = p.assume(_edge(order, adjacency, u, v))
            selected_u = p.apply(all_selected, u, valid_u)
            selected_v = p.apply(all_selected, v, valid_v)
            target.finish(p.apply(numbered, u, v, valid_u, valid_v,
                                  selected_u, selected_v, edge))
        source.finish(target.result)
    return source.result


def _numbering_witness(order, adjacency, parents):
    size = length(parents)
    return exists(Seq, lambda numbering: ((length(numbering) == order) &
                  ((lit(0) < size) & _parents_before_children(parents))) &
                  (_numbered_vertices(order, numbering, size) &
                   _numbered_edges(order, adjacency, parents, numbering)))


def _tree_hypotheses(order, adjacency):
    return (lit(0) < order, length(adjacency) == order * order,
            _undirected_acyclic(order, adjacency), _connected(order, adjacency))


@logos.theorem
def tree_parent_numbering(order: Int, adjacency: Seq):
    """Construct an edge-preserving parent numbering of every vertex of a finite tree."""
    return chain(*_tree_hypotheses(order, adjacency),
                 exists(Seq, lambda parents: _numbering_witness(order, adjacency, parents)))


@tree_parent_numbering.proof
def prove_tree_parent_numbering(p, order, adjacency):
    nonempty = p.assume(lit(0) < order)
    p.assume(length(adjacency) == order * order)
    undirected = p.assume(_undirected_acyclic(order, adjacency))
    connected = p.assume(_connected(order, adjacency))
    with p.negate(~(order < 0)) as nonnegative:
        nonnegative.finish(p.linear(False, using=[nonempty, nonnegative.assumption]))
    full = p.apply(_number_vertex_prefix, order, adjacency, order, nonempty, undirected,
                   connected, nonnegative.result, p.order("le_refl", order))
    parents, choice = p.obtain(full)
    numbering, bound = p.obtain(choice)
    state = bound.left()
    all_selected = bound.right()
    by_number = p.apply(_all_numbered_vertices, order, numbering, length(parents),
                        all_selected, state.right().right().left())
    by_edge = p.apply(_all_numbered_edges, order, adjacency, parents, numbering,
                      all_selected, state.right().right().right().left())
    properties = p.and_intro(state.left(), p.and_intro(by_number, by_edge))
    mask_witness = p.exists(_numbering_witness(order, adjacency, parents), numbering, properties)
    return p.witness(parents, mask_witness)


def _coloring_witness(order, adjacency):
    return exists(Seq, lambda numbering: exists(Int, lambda size:
        ((length(numbering) == order) & _numbered_vertices(order, numbering, size)) &
        _coloring_with_numbering(order, adjacency, numbering, size)))


@logos.theorem
def tree_two_coloring(order: Int, adjacency: Seq):
    """Construct a proper bit coloring for a nonempty finite simple undirected tree.

    The vertex set is 0 <= u < order. The symmetric matrix has no loop and
    no simple closed cycle. Connectedness supplies a simple path for every
    pair of vertices. The color of u is colors[numbering[u]].
    """
    return chain(*_tree_hypotheses(order, adjacency), _coloring_witness(order, adjacency))


@tree_two_coloring.proof
def prove_tree_two_coloring(p, order, adjacency):
    nonempty = p.assume(lit(0) < order)
    shape = p.assume(length(adjacency) == order * order)
    acyclic = p.assume(_undirected_acyclic(order, adjacency))
    connected = p.assume(_connected(order, adjacency))
    parents, choice = p.obtain(p.apply(tree_parent_numbering, order, adjacency,
                                        nonempty, shape, acyclic, connected))
    numbering, representation = p.obtain(choice)
    size = length(parents)
    bounds = representation.left().right()
    with p.negate(~(size < 1)) as positive:
        one = p.order("lt_succ_le", 0, size, using=[bounds.left()])
        positive.finish(p.linear(False, using=[one, positive.assumption]))
    colors = p.apply(color_graph_with_parent_numbering, order, adjacency, parents, numbering,
                     shape, representation.left().left(), bounds.right(), positive.result,
                     representation.right().left(), representation.right().right())
    fits = p.and_intro(representation.left().left(), representation.right().left())
    witness = p.exists(exists(Int, lambda size:
        ((length(numbering) == order) & _numbered_vertices(order, numbering, size)) &
        _coloring_with_numbering(order, adjacency, numbering, size)),
        size, p.and_intro(fits, colors))
    return p.witness(numbering, witness)
