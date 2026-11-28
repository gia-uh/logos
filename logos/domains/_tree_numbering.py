"""Construct parent numbers from an ordinary finite tree."""

import logos
from logos import Int, Seq, chain, exists, forall, length, lit, nth
from logos.domains.graph_theory import _append, _edge, _last_index, _path_edges, _path_vertices, _rewrite, _vertex
from logos.domains._numbering_update import (
    _constant_entries, _constant_sequence, _numbering_update_keeps_length,
    _numbering_update_reads_new_value, _replace_entry,
)
from logos.domains._simple_paths import _connected, _selected, _singleton_simple_path
from logos.domains._tree_attachment import (
    _attach_numbered_vertex, _interior_path_claim, _keeps_selected, _irreflexive, _new_selection_identifies_added,
    _newly_selected_gets_number, _numbered_edges_for_selection, _numbering_state,
    _selected_numbers_in_range, _selected_paths, _selected_singleton, _undirected_acyclic,
)
from logos.sequence import _singleton


def _root_mask(blank):
    return _replace_entry(blank, lit(0), lit(0))


def _root_vertex(p, order, nonempty):
    return p.and_intro(p.linear(lit(0) <= 0), nonempty)


@logos.theorem
def _root_only_selected(order: Int, blank: Seq, u: Int):
    return chain(length(blank) == order, lit(0) < order,
                 _constant_entries(blank, order, lit(-1)), _vertex(order, u),
                 _selected(_root_mask(blank), u),
                 (u == 0) & (nth(_root_mask(blank), u) == 0))


@_root_only_selected.proof
def _prove_root_only_selected(p, order, blank, u):
    size = p.assume(length(blank) == order)
    nonempty = p.assume(lit(0) < order)
    missing = p.assume(_constant_entries(blank, order, lit(-1)))
    valid_u = p.assume(_vertex(order, u))
    selected = p.assume(_selected(_root_mask(blank), u))
    valid_root = _root_vertex(p, order, nonempty)
    root_index = _rewrite(p, p.symm(size), valid_root, lambda n: _vertex(n, lit(0)))
    original_index = _rewrite(p, p.symm(size), valid_u, lambda n: _vertex(n, u))
    absent_u = p.apply(missing, u, valid_u.left(), valid_u.right())
    with p.negate(~_selected(blank, u)) as not_old:
        not_old.finish(p.linear(False, using=[absent_u, not_old.assumption]))
    root = p.apply(_new_selection_identifies_added, blank, 0, 0, u,
                   root_index, original_index, not_old.result, selected)
    ordinal = p.apply(_numbering_update_reads_new_value, blank, 0, 0,
                      root_index.left(), root_index.right())
    return p.and_intro(root, _rewrite(p, p.symm(root), ordinal,
                                     lambda v: nth(_root_mask(blank), v) == 0))


@logos.theorem
def _root_numbers_in_range(order: Int, blank: Seq):
    return chain(length(blank) == order, lit(0) < order,
                 _constant_entries(blank, order, lit(-1)),
                 _selected_numbers_in_range(order, _root_mask(blank), length(_singleton(0))))


@_root_numbers_in_range.proof
def _prove_root_range(p, order, blank):
    size = p.assume(length(blank) == order)
    nonempty = p.assume(lit(0) < order)
    missing = p.assume(_constant_entries(blank, order, lit(-1)))
    with p.fix("u") as fixed:
        u = fixed.variable
        valid = p.assume(_vertex(order, u))
        selected = p.assume(_selected(_root_mask(blank), u))
        ordinal = p.apply(_root_only_selected, order, blank, u, size, nonempty,
                          missing, valid, selected).right()
        cap = length(_singleton(0))
        zero_range = p.and_intro(p.linear(lit(0) <= 0),
                                 p.linear(lit(0) < cap, using=[p.order("seq_singleton_len", 0)]))
        fixed.finish(_rewrite(p, p.symm(ordinal), zero_range, lambda j: _vertex(cap, j)))
    return fixed.result


@logos.theorem
def _root_preserves_edges(order: Int, adjacency: Seq, blank: Seq):
    return chain(length(blank) == order, lit(0) < order,
                 _constant_entries(blank, order, lit(-1)), _irreflexive(order, adjacency),
                 _numbered_edges_for_selection(order, adjacency, _singleton(0), _root_mask(blank)))


@_root_preserves_edges.proof
def _prove_root_edges_vacuous(p, order, adjacency, blank):
    size = p.assume(length(blank) == order)
    nonempty = p.assume(lit(0) < order)
    missing = p.assume(_constant_entries(blank, order, lit(-1)))
    no_loops = p.assume(_irreflexive(order, adjacency))
    no_root_loop = p.apply(no_loops, 0, _root_vertex(p, order, nonempty))
    mask = _root_mask(blank)
    with p.fix("u") as source:
        u = source.variable
        with p.fix("v") as target:
            v = target.variable
            valid_u = p.assume(_vertex(order, u))
            valid_v = p.assume(_vertex(order, v))
            selected_u = p.assume(_selected(mask, u))
            selected_v = p.assume(_selected(mask, v))
            edge = p.assume(_edge(order, adjacency, u, v))
            first = p.apply(_root_only_selected, order, blank, u, size, nonempty, missing,
                            valid_u, selected_u).left()
            last = p.apply(_root_only_selected, order, blank, v, size, nonempty, missing,
                           valid_v, selected_v).left()
            loop = _rewrite(p, first, edge, lambda x: _edge(order, adjacency, x, v))
            loop = _rewrite(p, last, loop, lambda y: _edge(order, adjacency, lit(0), y))
            target.finish(p.ex_falso(p.not_elim(no_root_loop, loop)))
        source.finish(target.result)
    return source.result


@logos.theorem
def _root_is_connected(order: Int, adjacency: Seq, blank: Seq):
    return chain(length(blank) == order, lit(0) < order,
                 _constant_entries(blank, order, lit(-1)),
                 _selected_paths(order, adjacency, _root_mask(blank)))


@_root_is_connected.proof
def _prove_root_connected(p, order, adjacency, blank):
    size = p.assume(length(blank) == order)
    nonempty = p.assume(lit(0) < order)
    missing = p.assume(_constant_entries(blank, order, lit(-1)))
    mask = _root_mask(blank)
    zero = lit(0)
    with p.fix("u") as source:
        u = source.variable
        with p.fix("v") as target:
            v = target.variable
            valid_u = p.assume(_vertex(order, u))
            valid_v = p.assume(_vertex(order, v))
            selected_u = p.assume(_selected(mask, u))
            selected_v = p.assume(_selected(mask, v))
            first = p.apply(_root_only_selected, order, blank, u, size, nonempty, missing,
                            valid_u, selected_u).left()
            last = p.apply(_root_only_selected, order, blank, v, size, nonempty, missing,
                           valid_v, selected_v).left()
            simple = p.apply(_singleton_simple_path, order, adjacency, 0,
                             _root_vertex(p, order, nonempty))
            inside = p.apply(_selected_singleton, mask, u, selected_u)
            inside = _rewrite(p, first, inside,
                              lambda x: forall(Int, lambda k: chain(
                                  lit(0) <= k, k < length(_singleton(x)),
                                  _selected(mask, nth(_singleton(x), k)))))
            root_path = p.exists(_interior_path_claim(order, adjacency, mask, zero, zero),
                                 _singleton(0), p.and_intro(simple, inside))
            path_from_u = _rewrite(p, p.symm(first), root_path,
                                   lambda x: _interior_path_claim(order, adjacency, mask, x, zero))
            target.finish(_rewrite(p, p.symm(last), path_from_u,
                                    lambda y: _interior_path_claim(order, adjacency, mask, u, y)))
        source.finish(target.result)
    return source.result


@logos.theorem
def _smallest_numbering(order: Int, adjacency: Seq):
    return chain(lit(0) < order, _irreflexive(order, adjacency),
                 exists(Seq, lambda mask: _numbering_state(order, adjacency, _singleton(0), mask)))


@_smallest_numbering.proof
def _prove_initial_numbering(p, order, adjacency):
    nonempty = p.assume(lit(0) < order)
    no_loops = p.assume(_irreflexive(order, adjacency))
    with p.negate(~(order < 0)) as nonnegative:
        nonnegative.finish(p.linear(False, using=[nonempty, nonnegative.assumption]))
    blank, constant = p.obtain(p.apply(_constant_sequence, order, -1, nonnegative.result))
    root = _root_vertex(p, order, nonempty)
    index = _rewrite(p, p.symm(constant.left()), root, lambda n: _vertex(n, lit(0)))
    length_after_update = p.apply(_numbering_update_keeps_length, blank, 0, 0,
                                  index.left(), index.right())
    shape = p.trans(length_after_update, constant.left())
    mask = _root_mask(blank)
    parents = _singleton(0)
    length_one = p.order("seq_singleton_len", 0)
    has_root = p.linear(lit(0) < length(parents), using=[length_one])
    selected = p.apply(_newly_selected_gets_number, blank, 0, 0, index, p.linear(lit(-1) < 0))
    earlier = p.apply(_root_parent_order)
    ranges = p.apply(_root_numbers_in_range, order, blank, constant.left(), nonempty, constant.right())
    edges = p.apply(_root_preserves_edges, order, adjacency, blank, constant.left(), nonempty,
                    constant.right(), no_loops)
    paths = p.apply(_root_is_connected, order, adjacency, blank, constant.left(), nonempty,
                    constant.right())
    state = p.and_intro(p.and_intro(shape, p.and_intro(has_root, earlier)),
                        p.and_intro(selected, p.and_intro(ranges, p.and_intro(edges, paths))))
    return p.witness(mask, state)


@logos.theorem
def _root_parent_order(j: Int):
    parents = _singleton(0)
    return chain(lit(0) < j, j < length(parents), _vertex(j, nth(parents, j)))


@_root_parent_order.proof
def _prove_root_parent_order(p, j):
    positive = p.assume(lit(0) < j)
    upper = p.assume(j < length(_singleton(0)))
    at_least_one = p.order("lt_succ_le", 0, j, using=[positive])
    length_one = p.order("seq_singleton_len", 0)
    return p.ex_falso(p.linear(False, using=[upper, at_least_one, length_one]))


@logos.theorem
def _selection_reflexive(order: Int, mask: Seq, u: Int):
    return chain(_vertex(order, u), _selected(mask, u), _selected(mask, u))


@_selection_reflexive.proof
def _prove_selection_reflexive(p, order, mask, u):
    p.assume(_vertex(order, u))
    return p.assume(_selected(mask, u))


@logos.theorem
def _selection_transitive(order: Int, before: Seq, between: Seq, after: Seq):
    return chain(_keeps_selected(order, before, between), _keeps_selected(order, between, after),
                 _keeps_selected(order, before, after))


@_selection_transitive.proof
def _prove_selection_transitive(p, order, before, between, after):
    first = p.assume(_keeps_selected(order, before, between))
    second = p.assume(_keeps_selected(order, between, after))
    with p.fix("u") as fixed:
        u = fixed.variable
        valid = p.assume(_vertex(order, u))
        selected = p.assume(_selected(before, u))
        mid = p.apply(first, u, valid, selected)
        fixed.finish(p.apply(second, u, valid, mid))
    return fixed.result


def _updated_to_include(order, adjacency, initial, u, parents, mask):
    return _numbering_state(order, adjacency, parents, mask) & (
        _keeps_selected(order, initial, mask) & _selected(mask, u))


def _includes_with_mask(order, adjacency, initial, u, parents):
    return exists(Seq, lambda mask: _updated_to_include(
        order, adjacency, initial, u, parents, mask))


def _numbering_includes(order, adjacency, initial, u):
    return exists(Seq, lambda parents: _includes_with_mask(order, adjacency, initial, u, parents))


def _pack_numbering(p, order, adjacency, initial, u, parents, mask, state, keeps, selected):
    properties = p.and_intro(state, p.and_intro(keeps, selected))
    chosen_mask = p.exists(_includes_with_mask(order, adjacency, initial, u, parents), mask,
                           properties)
    return p.exists(_numbering_includes(order, adjacency, initial, u), parents, chosen_mask)


@logos.theorem
def _number_path_prefix(order: Int, adjacency: Seq, initial_parents: Seq,
                        initial_mask: Seq, path: Seq, end: Int):
    return chain(lit(0) < order, _undirected_acyclic(order, adjacency),
                 _numbering_state(order, adjacency, initial_parents, initial_mask),
                 _path_vertices(order, path), _path_edges(order, adjacency, path),
                 _selected(initial_mask, nth(path, 0)), ~(end < 0), end < length(path),
                 _numbering_includes(order, adjacency, initial_mask, nth(path, end)))


@_number_path_prefix.proof
def _prove_number_path_prefix(p, order, adjacency, initial_parents, initial_mask, path, end):
    nonempty = p.assume(lit(0) < order)
    tree = p.assume(_undirected_acyclic(order, adjacency))
    initial_state = p.assume(_numbering_state(order, adjacency, initial_parents, initial_mask))
    vertices = p.assume(_path_vertices(order, path))
    edges = p.assume(_path_edges(order, adjacency, path))
    starts_selected = p.assume(_selected(initial_mask, nth(path, 0)))
    nonnegative = p.assume(~(end < 0))
    with p.induction(end, nonnegative=nonnegative) as induction:
        with induction.base() as base:
            p.assume(lit(0) < length(path))
            unchanged = p.apply(_selection_reflexive, order, initial_mask)
            base.finish(_pack_numbering(p, order, adjacency, initial_mask, nth(path, 0),
                                       initial_parents, initial_mask, initial_state, unchanged,
                                       starts_selected))
        with induction.step() as step:
            k = step.variable
            inside = p.assume(k + 1 < length(path))
            inside_old = p.linear(k < length(path), using=[inside])
            parents, choice = p.obtain(p.apply(step.hypothesis, inside_old))
            mask, old = p.obtain(choice)
            selected_parent = old.right().right()
            parent, added = nth(path, k), nth(path, k + 1)
            lower = p.order("not_lt_le", k, 0, using=[step.nonnegative])
            successor_lower = p.linear(lit(0) <= k + 1, using=[lower])
            parent_vertex = p.apply(vertices, k, lower, inside_old)
            added_vertex = p.apply(vertices, k + 1, successor_lower, inside)
            edge = p.apply(edges, k, lower, inside)
            with p.cases(p.order("lt_decidable", -1, nth(mask, added))) as cases:
                with cases.left() as already:
                    cases.finish(_pack_numbering(p, order, adjacency, initial_mask, added,
                                                parents, mask, old.left(), old.right().left(), already))
                with cases.right() as fresh:
                    attached = p.apply(_attach_numbered_vertex, order, adjacency, parents, mask,
                                       parent, added, nonempty, tree, old.left(), parent_vertex,
                                       added_vertex, selected_parent, fresh, edge)
                    new_parents = _append(parents, nth(mask, parent))
                    new_mask = _replace_entry(mask, added, length(parents))
                    kept = p.apply(_selection_transitive, order, initial_mask, mask,
                                   new_mask, old.right().left(), attached.right().left())
                    cases.finish(_pack_numbering(p, order, adjacency, initial_mask, added,
                                                new_parents, new_mask, attached.left(), kept,
                                                attached.right().right()))
            step.finish(cases.result)
    return induction.result


def _selected_prefix(mask, end):
    return forall(Int, lambda u: _vertex(end, u) >> _selected(mask, u))


@logos.theorem
def _empty_selection_prefix(mask: Seq, u: Int):
    return _vertex(lit(0), u) >> _selected(mask, u)


@_empty_selection_prefix.proof
def _prove_empty_selection_prefix(p, mask, u):
    impossible = p.assume(_vertex(lit(0), u))
    return p.ex_falso(p.linear(False, using=[impossible.left(), impossible.right()]))


@logos.theorem
def _extend_selected_prefix(order: Int, old: Seq, new: Seq, end: Int):
    return chain(end + 1 <= order, _selected_prefix(old, end),
                 _keeps_selected(order, old, new), _selected(new, end),
                 _selected_prefix(new, end + 1))


@_extend_selected_prefix.proof
def _prove_extend_selected_prefix(p, order, old, new, end):
    fits = p.assume(end + 1 <= order)
    prior = p.assume(_selected_prefix(old, end))
    kept = p.assume(_keeps_selected(order, old, new))
    next_vertex = p.assume(_selected(new, end))
    with p.fix("u") as fixed:
        u = fixed.variable
        valid = p.assume(_vertex(end + 1, u))
        with p.cases(p.order("lt_decidable", u, end)) as cases:
            with cases.left() as before:
                originally = p.apply(prior, u, p.and_intro(valid.left(), before))
                graph_bound = p.linear(u < order, using=[valid.right(), fits])
                cases.finish(p.apply(kept, u, p.and_intro(valid.left(), graph_bound), originally))
            with cases.right() as not_before:
                end_index = _last_index(p, u, end, not_before, valid.right())
                cases.finish(_rewrite(p, p.symm(end_index), next_vertex, lambda v: _selected(new, v)))
        fixed.finish(cases.result)
    return fixed.result


def _numbering_for_prefix(order, adjacency, end, parents):
    return exists(Seq, lambda mask: _numbering_state(order, adjacency, parents, mask) &
                  _selected_prefix(mask, end))


def _all_prefix_numbering_claim(order, adjacency, end):
    return exists(Seq, lambda parents: _numbering_for_prefix(order, adjacency, end, parents))


def _pack_vertex_prefix(p, order, adjacency, end, parents, mask, state, selected):
    inner = p.exists(_numbering_for_prefix(order, adjacency, end, parents), mask,
                     p.and_intro(state, selected))
    return p.exists(_all_prefix_numbering_claim(order, adjacency, end), parents, inner)


@logos.theorem
def _number_vertex_prefix(order: Int, adjacency: Seq, end: Int):
    return chain(lit(0) < order, _undirected_acyclic(order, adjacency),
                 _connected(order, adjacency), ~(end < 0), end <= order,
                 _all_prefix_numbering_claim(order, adjacency, end))


@_number_vertex_prefix.proof
def _prove_number_vertex_prefix(p, order, adjacency, end):
    nonempty = p.assume(lit(0) < order)
    tree = p.assume(_undirected_acyclic(order, adjacency))
    connected = p.assume(_connected(order, adjacency))
    nonnegative = p.assume(~(end < 0))
    root = _root_vertex(p, order, nonempty)
    with p.induction(end, nonnegative=nonnegative) as induction:
        with induction.base() as base:
            p.assume(lit(0) <= order)
            mask, state = p.obtain(p.apply(_smallest_numbering, order, adjacency, nonempty,
                                            tree.right().left()))
            base.finish(_pack_vertex_prefix(p, order, adjacency, lit(0), _singleton(0),
                                            mask, state, p.apply(_empty_selection_prefix, mask)))
        with induction.step() as step:
            k = step.variable
            fits = p.assume(k + 1 <= order)
            prev_fits = p.linear(k <= order, using=[fits])
            parents, choice = p.obtain(p.apply(step.hypothesis, prev_fits))
            mask, old = p.obtain(choice)
            lower = p.order("not_lt_le", k, 0, using=[step.nonnegative])
            in_graph = p.linear(k < order, using=[fits])
            target = p.and_intro(lower, in_graph)

            # Connectedness supplies a finite simple path, independent of
            # the numbering constructed so far.
            path, simple = p.obtain(p.apply(connected, 0, k, root, target))
            endpoints = simple.left().right()
            size = length(path)
            last = size - 1
            starts_selected = _rewrite(p, p.symm(endpoints.left()), old.left().right().left(),
                                        lambda u: _selected(mask, u))
            one_le_size = p.order("lt_succ_le", 0, size, using=[simple.left().left()])
            with p.negate(~(last < 0)) as valid_last:
                valid_last.finish(p.linear(False, using=[one_le_size, valid_last.assumption]))
            last_in_path = p.linear(last < size)
            reached = p.apply(_number_path_prefix, order, adjacency, parents, mask, path, last,
                              nonempty, tree, old.left(), simple.right().left(),
                              simple.right().right().left(), starts_selected,
                              valid_last.result, last_in_path)
            grown_parents, grown_choice = p.obtain(reached)
            grown_mask, grown = p.obtain(grown_choice)
            next_numbered = _rewrite(p, endpoints.right(), grown.right().right(),
                                      lambda u: _selected(grown_mask, u))
            coverage = p.apply(_extend_selected_prefix, order, mask, grown_mask, k,
                               fits, old.right(), grown.right().left(), next_numbered)
            step.finish(_pack_vertex_prefix(p, order, adjacency, k + 1, grown_parents,
                                            grown_mask, grown.left(), coverage))
    return induction.result
