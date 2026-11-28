"""General theorems about graphs presented by sequences of integers."""

import logos
from logos import Int, Prop, Seq, chain, exists, forall, length, lit, nth
from logos.kernel import EqSubst
from logos.sequence import _concat, _singleton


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


def _parents_before_children(parents):
    return forall(Int, lambda j: chain(
        lit(0) < j, j < length(parents),
        (lit(0) <= nth(parents, j)) & (nth(parents, j) < j)))


def _color_bits(colors, size):
    return forall(Int, lambda j: chain(lit(0) <= j, j < size,
        (lit(0) <= nth(colors, j)) & (nth(colors, j) <= 1)))


def _different_on_parent_edges(parents, colors, size):
    return forall(Int, lambda j: chain(lit(0) < j, j < size,
        ~(nth(colors, j) == nth(colors, nth(parents, j)))))


def _proper_coloring(parents, size, colors):
    return (length(colors) == size) & (
        _color_bits(colors, size) & _different_on_parent_edges(parents, colors, size))


def _sized_coloring(parents, size):
    return exists(Seq, lambda colors: _proper_coloring(parents, size, colors))


def _with_coloring(parents, size, result):
    return forall(Seq, lambda colors: _proper_coloring(parents, size, colors) >> result)


def _constructs_coloring(parents, size):
    # To use a constructed witness, say what to prove from a proper coloring.
    return forall(Prop, lambda result: _with_coloring(parents, size, result) >> result)


def _rewrite(p, equation, fact, predicate):
    """Transport a fact across equality in the precise context given."""
    left, right = equation.statement.left, equation.statement.right
    hole = logos.var("hole", Int)
    return p._fact(predicate(right), EqSubst(
        equation.proof, hole, predicate(hole), p._match_fact(predicate(left), fact)))


def _append(colors, color):
    return _concat(colors, _singleton(color))


def _last_index(p, index, size, not_before, below_successor):
    lower = p.order("not_lt_le", index, size, using=[not_before])
    upper = p.order("lt_add_one_le", index, size, using=[below_successor])
    return p.order("le_antisymm", index, size, using=[lower, upper])


def _linear_eq(p, lhs, rhs, *using):
    forward = p.linear(lhs <= rhs, using=using)
    backward = p.linear(rhs <= lhs, using=using)
    return p.order("le_antisymm", lhs, rhs, using=[forward, backward])


def _read_last(p, colors, color):
    zero = lit(0)
    one = p.order("seq_singleton_len", color)
    below_one = p.linear(zero < 1)
    below_singleton = p.subst(below_one, p.symm(one))
    right = p.order("seq_concat_right_at", colors, _singleton(color), zero,
                    using=[p.and_intro(p.linear(zero <= 0), below_singleton)])
    shift = _linear_eq(p, length(colors) + zero, length(colors))
    at_last = p.subst(right, shift)
    return p.trans(at_last, p.order("seq_singleton_at", color))


def _read_old(p, colors, color, i, lower, upper):
    return p.order("seq_concat_left_at", colors, _singleton(color), i,
                   using=[p.and_intro(lower, upper)])


@logos.theorem
def _opposite_differs(bit: Int):
    return chain(lit(0) <= bit, bit <= 1, ~(lit(1) - bit == bit))


@_opposite_differs.proof
def _prove_opposite_differs(p, bit):
    p.assume(lit(0) <= bit)
    p.assume(bit <= 1)
    with p.negate() as negation:
        with p.cases(p.order("lt_decidable", lit(0), bit)) as cases:
            with cases.left() as positive:
                # A positive integer is at least one.
                negative = p.linear(-bit < lit(-1) + 1, using=[positive])
                at_most_minus_one = p.order("lt_add_one_le", -bit, lit(-1), using=[negative])
                at_least_one = p.linear(lit(1) <= bit, using=[at_most_minus_one])
                cases.finish(p.linear(False, using=[at_least_one, negation.assumption]))
            with cases.right() as not_positive:
                at_most_zero = p.order("not_lt_le", lit(0), bit, using=[not_positive])
                cases.finish(p.linear(False, using=[at_most_zero, negation.assumption]))
        negation.finish(cases.result)
    return negation.result


@logos.theorem
def _root_bits(j: Int):
    color = nth(_singleton(0), j)
    return chain(lit(0) <= j, j < 1, (lit(0) <= color) & (color <= 1))


@_root_bits.proof
def _prove_root_bits(p, j):
    lower = p.assume(lit(0) <= j)
    upper = p.assume(j < 1)
    below_successor = p.linear(j < lit(0) + 1, using=[upper])
    at_most_zero = p.order("lt_add_one_le", j, lit(0), using=[below_successor])
    at_zero = p.order("le_antisymm", j, lit(0), using=[at_most_zero, lower])
    at_root = _rewrite(p, p.symm(at_zero), p.order("seq_singleton_at", lit(0)),
                       lambda index: nth(_singleton(0), index) == 0)
    return p.and_intro(p.linear(lit(0) <= nth(_singleton(0), j), using=[at_root]),
                       p.linear(nth(_singleton(0), j) <= 1, using=[at_root]))


@logos.theorem
def _root_edges(parents: Seq, j: Int):
    root = _singleton(0)
    return chain(lit(0) < j, j < 1, ~(nth(root, j) == nth(root, nth(parents, j))))


@_root_edges.proof
def _prove_root_edges(p, parents, j):
    positive = p.assume(lit(0) < j)
    upper = p.assume(j < 1)
    below_successor = p.linear(j < lit(0) + 1, using=[upper])
    at_most_zero = p.order("lt_add_one_le", j, lit(0), using=[below_successor])
    return p.ex_falso(p.linear(False, using=[positive, at_most_zero]))


@logos.theorem
def _append_bit(colors: Seq, bit: Int):
    return chain(_color_bits(colors, length(colors)), lit(0) <= bit, bit <= 1,
                 _color_bits(_append(colors, bit), length(colors) + 1))


@_append_bit.proof
def _prove_append_bit(p, colors, bit):
    bits = p.assume(_color_bits(colors, length(colors)))
    bit_lower = p.assume(lit(0) <= bit)
    bit_upper = p.assume(bit <= 1)
    with p.fix("i") as fixed:
        i = fixed.variable
        lower = p.assume(lit(0) <= i)
        upper = p.assume(i < length(colors) + 1)
        with p.cases(p.order("lt_decidable", i, length(colors))) as cases:
            with cases.left() as before:
                old_bit = p.apply(bits, i, lower, before)
                old_read = _read_old(p, colors, bit, i, lower, before)
                joined = nth(_append(colors, bit), i)
                cases.finish(p.and_intro(
                    p.linear(lit(0) <= joined, using=[old_read, old_bit.left()]),
                    p.linear(joined <= 1, using=[old_read, old_bit.right()])))
            with cases.right() as not_before:
                last = _last_index(p, i, length(colors), not_before, upper)
                read = p.subst(_read_last(p, colors, bit), p.symm(last))
                joined = nth(_append(colors, bit), i)
                cases.finish(p.and_intro(
                    p.linear(lit(0) <= joined, using=[read, bit_lower]),
                    p.linear(joined <= 1, using=[read, bit_upper])))
        fixed.finish(cases.result)
    return fixed.result


@logos.theorem
def _append_leaf_edges(parents: Seq, colors: Seq):
    size = length(colors)
    bit = nth(colors, nth(parents, size))
    return chain(_parents_before_children(parents), lit(0) < size, size < length(parents),
                 _color_bits(colors, size), _different_on_parent_edges(parents, colors, size),
                 _different_on_parent_edges(parents, _append(colors, lit(1) - bit), size + 1))


@_append_leaf_edges.proof
def _prove_append_leaf_edges(p, parents, colors):
    size = length(colors)
    parent_order = p.assume(_parents_before_children(parents))
    nonempty = p.assume(lit(0) < size)
    grows = p.assume(size < length(parents))
    bits = p.assume(_color_bits(colors, size))
    edges = p.assume(_different_on_parent_edges(parents, colors, size))
    leaf_parent = nth(parents, size)
    parent_bit = nth(colors, leaf_parent)
    leaf_bit = lit(1) - parent_bit

    with p.fix("j") as fixed:
        j = fixed.variable
        positive = p.assume(lit(0) < j)
        within_grown = p.assume(j < size + 1)
        with p.cases(p.order("lt_decidable", j, size)) as cases:
            with cases.left() as before:
                # Both ends of an old edge stay in the old prefix.
                in_parents = p.linear(j < length(parents), using=[before, grows])
                parent = p.apply(parent_order, j, positive, in_parents)
                parent_before = p.linear(nth(parents, j) < size, using=[parent.right(), before])
                child_nonnegative = p.linear(lit(0) <= j, using=[positive])
                child_read = _read_old(p, colors, leaf_bit, j, child_nonnegative, before)
                parent_read = _read_old(p, colors, leaf_bit, nth(parents, j),
                                        parent.left(), parent_before)
                old_edge = p.apply(edges, j, positive, before)
                cases.finish(p.subst(p.subst(old_edge, p.symm(child_read)), p.symm(parent_read)))
            with cases.right() as not_before:
                # The only new edge is between the appended leaf and its parent.
                last = _last_index(p, j, size, not_before, within_grown)
                parent = p.apply(parent_order, size, nonempty, grows)
                bit = p.apply(bits, leaf_parent, parent.left(), parent.right())
                differs = p.apply(_opposite_differs, parent_bit, bit.left(), bit.right())
                child_read = _read_last(p, colors, leaf_bit)
                parent_read = _read_old(p, colors, leaf_bit, leaf_parent, parent.left(), parent.right())
                new_edge = _rewrite(p, p.symm(child_read), differs,
                                    lambda child: ~(child == parent_bit))
                joined = _append(colors, leaf_bit)
                new_edge = _rewrite(p, p.symm(parent_read), new_edge,
                                    lambda parent: ~(nth(joined, size) == parent))
                cases.finish(_rewrite(p, p.symm(last), new_edge, lambda index:
                    ~(nth(joined, index) == nth(joined, nth(parents, index)))))
        fixed.finish(cases.result)
    return fixed.result


def _extend_coloring(p, parents, k, colors, proper, parent_order, grows, one_le_k):
    prefix_length = proper.left()
    bits, edges = proper.right().left(), proper.right().right()
    bits = p.subst(bits, p.symm(prefix_length))
    edges = p.subst(edges, p.symm(prefix_length))
    prefix_positive = p.linear(lit(0) < length(colors), using=[one_le_k, prefix_length])
    grows = p.subst(grows, p.symm(prefix_length))
    parent = nth(parents, length(colors))
    parent_bounds = p.apply(parent_order, length(colors), prefix_positive, grows)
    parent_color = p.apply(bits, parent, parent_bounds.left(), parent_bounds.right())
    # Append the opposite bit. Old entries keep their colors.
    bit = lit(1) - nth(colors, parent)
    grown = _append(colors, bit)
    lower = p.linear(lit(0) <= bit, using=[parent_color.right()])
    upper = p.linear(bit <= 1, using=[parent_color.left()])
    grown_bits = p.apply(_append_bit, colors, bit, bits, lower, upper)
    grown_edges = p.apply(_append_leaf_edges, parents, colors, parent_order,
                          prefix_positive, grows, bits, edges)
    grown_length = p.order("seq_concat_len", colors, _singleton(bit))
    grown_length = p.subst(grown_length, p.order("seq_singleton_len", bit))
    grown_length = _rewrite(p, prefix_length, grown_length,
                            lambda n: length(grown) == n + 1)
    # Substitute the prefix length in the bounds only. Keep the witness
    # term itself unchanged on both sides of existential introduction.
    size_equation = _linear_eq(p, length(colors) + 1, k + 1, prefix_length)
    invariants = _rewrite(p, size_equation, p.and_intro(grown_bits, grown_edges),
                          lambda n: _color_bits(grown, n) &
                          _different_on_parent_edges(parents, grown, n))
    return grown, p.and_intro(grown_length, invariants)


@logos.theorem
def _construct_parent_tree_prefix(parents: Seq, size: Int):
    return chain(_parents_before_children(parents), ~(size < 1), size <= length(parents),
                 _constructs_coloring(parents, size))


@_construct_parent_tree_prefix.proof
def _prove_construct_parent_tree_prefix(p, parents, size):
    parent_order = p.assume(_parents_before_children(parents))
    nonempty = p.assume(~(size < 1))
    with p.induction(size, 1, nonnegative=nonempty) as induction:
        with induction.base() as base:
            p.assume(lit(1) <= length(parents))
            with p.fix("result") as fixed:
                use_root = p.assume(_with_coloring(parents, lit(1), fixed.variable))
                # A lone root can be colored zero. It has no parent edge.
                root = _singleton(0)
                root_length = p.order("seq_singleton_len", lit(0))
                bits = p.apply(_root_bits)
                edges = p.apply(_root_edges, parents)
                fixed.finish(p.apply(use_root, root, p.and_intro(root_length, p.and_intro(bits, edges))))
            base.finish(fixed.result)
        with induction.step() as step:
            k = step.variable
            fits = p.assume(k + 1 <= length(parents))
            grows = p.linear(k < length(parents), using=[fits])
            prefix_fits = p.linear(k <= length(parents), using=[fits])
            one_le_k = p.order("not_lt_le", k, 1, using=[step.nonnegative])
            with p.fix("result") as fixed:
                result = fixed.variable
                use_grown = p.assume(_with_coloring(parents, k + 1, result))
                # Obtain old colors by supplying what to do with them.
                previous = p.apply(step.hypothesis, prefix_fits, result)
                continuation = p.apply(_extend_then_use_lemma, parents, k, result,
                                       parent_order, grows, one_le_k, use_grown)
                fixed.finish(p.apply(previous, continuation))
            step.finish(fixed.result)
    return induction.result


@logos.theorem
def _extend_then_use_lemma(parents: Seq, k: Int, result: Prop):
    return chain(_parents_before_children(parents), k < length(parents), lit(1) <= k,
                 _with_coloring(parents, k + 1, result), _with_coloring(parents, k, result))


@_extend_then_use_lemma.proof
def _prove_extend_then_use_lemma(p, parents, k, result):
    parent_order = p.assume(_parents_before_children(parents))
    grows = p.assume(k < length(parents))
    one_le_k = p.assume(lit(1) <= k)
    use_grown = p.assume(_with_coloring(parents, k + 1, result))
    with p.fix("colors") as fixed:
        colors = fixed.variable
        proper = p.assume(_proper_coloring(parents, k, colors))
        grown, grown_proper = _extend_coloring(p, parents, k, colors, proper,
                                              parent_order, grows, one_le_k)
        fixed.finish(p.apply(use_grown, grown, grown_proper))
    return fixed.result


@logos.theorem
def _introduce_coloring(parents: Seq, size: Int, colors: Seq):
    return _proper_coloring(parents, size, colors) >> _sized_coloring(parents, size)


@_introduce_coloring.proof
def _prove_introduce_coloring(p, parents, size, colors):
    proper = p.assume(_proper_coloring(parents, size, colors))
    return p.witness(colors, proper)


@logos.theorem
def color_parent_tree_prefix(parents: Seq, size: Int):
    """Construct a bit coloring for a nonempty prefix of a numbered parent tree."""
    return chain(_parents_before_children(parents), ~(size < 1), size <= length(parents),
                 _sized_coloring(parents, size))


@color_parent_tree_prefix.proof
def prove_color_parent_tree_prefix(p, parents, size):
    parents_valid = p.assume(_parents_before_children(parents))
    nonempty = p.assume(~(size < 1))
    fits = p.assume(size <= length(parents))
    package = p.apply(_introduce_coloring, parents, size)
    return p.apply(_construct_parent_tree_prefix, parents, size, parents_valid, nonempty,
                   fits, _sized_coloring(parents, size), package)


def _numbered_vertices(order, numbering, size):
    return forall(Int, lambda u: _vertex(order, u) >> _vertex(size, nth(numbering, u)))


def _parent_edge(parents, child, parent):
    return (lit(0) < child) & (nth(parents, child) == parent)


def _numbered_edges(order, adjacency, parents, numbering):
    def preserved(u, v):
        i, j = nth(numbering, u), nth(numbering, v)
        return chain(_vertex(order, u), _vertex(order, v), _edge(order, adjacency, u, v),
                     _parent_edge(parents, i, j) | _parent_edge(parents, j, i))

    return forall(Int, Int, preserved)


def _pullback_color(colors, numbering, u):
    return nth(colors, nth(numbering, u))


@logos.theorem
def _pullback_bits(order: Int, numbering: Seq, colors: Seq, size: Int):
    return chain(_numbered_vertices(order, numbering, size), _color_bits(colors, size),
                 forall(Int, lambda u: _vertex(order, u) >>
                        ((lit(0) <= _pullback_color(colors, numbering, u)) &
                         (_pullback_color(colors, numbering, u) <= 1))))


@_pullback_bits.proof
def _prove_pullback_bits(p, order, numbering, colors, size):
    numbered = p.assume(_numbered_vertices(order, numbering, size))
    bits = p.assume(_color_bits(colors, size))
    with p.fix("u") as vertex:
        u = vertex.variable
        source = p.assume(_vertex(order, u))
        index = p.apply(numbered, u, source)
        vertex.finish(p.apply(bits, nth(numbering, u), index.left(), index.right()))
    return vertex.result


@logos.theorem
def _pullback_edges(order: Int, adjacency: Seq, parents: Seq, numbering: Seq, colors: Seq, size: Int):
    return chain(_numbered_vertices(order, numbering, size),
                 _numbered_edges(order, adjacency, parents, numbering),
                 _different_on_parent_edges(parents, colors, size),
                 forall(Int, Int, lambda u, v: chain(
                     _vertex(order, u), _vertex(order, v), _edge(order, adjacency, u, v),
                     ~(_pullback_color(colors, numbering, u) ==
                       _pullback_color(colors, numbering, v)))))


@_pullback_edges.proof
def _prove_pullback_edges(p, order, adjacency, parents, numbering, colors, size):
    numbered = p.assume(_numbered_vertices(order, numbering, size))
    preserves = p.assume(_numbered_edges(order, adjacency, parents, numbering))
    different = p.assume(_different_on_parent_edges(parents, colors, size))
    with p.fix("u") as source:
        u = source.variable
        with p.fix("v") as target:
            v = target.variable
            has_u = p.assume(_vertex(order, u))
            has_v = p.assume(_vertex(order, v))
            edge = p.assume(_edge(order, adjacency, u, v))
            i, j = nth(numbering, u), nth(numbering, v)
            with p.cases(p.apply(preserves, u, v, has_u, has_v, edge)) as orientation:
                with orientation.left() as i_child:
                    i_range = p.apply(numbered, u, has_u)
                    distinct = p.apply(different, i, i_child.left(), i_range.right())
                    proof = _rewrite(p, i_child.right(), distinct,
                                     lambda parent: ~(nth(colors, i) == nth(colors, parent)))
                    orientation.finish(proof)
                with orientation.right() as j_child:
                    j_range = p.apply(numbered, v, has_v)
                    distinct = p.apply(different, j, j_child.left(), j_range.right())
                    proof = _rewrite(p, j_child.right(), distinct,
                                     lambda parent: ~(nth(colors, j) == nth(colors, parent)))
                    with p.negate() as reversed_edge:
                        reversed_edge.finish(p.not_elim(proof, p.symm(reversed_edge.assumption)))
                    orientation.finish(reversed_edge.result)
            target.finish(orientation.result)
        source.finish(target.result)
    return source.result


def _original_coloring(order, adjacency, numbering, colors):
    bits = forall(Int, lambda u: _vertex(order, u) >>
                  ((lit(0) <= _pullback_color(colors, numbering, u)) &
                   (_pullback_color(colors, numbering, u) <= 1)))
    edges = forall(Int, Int, lambda u, v: chain(
        _vertex(order, u), _vertex(order, v), _edge(order, adjacency, u, v),
        ~(_pullback_color(colors, numbering, u) == _pullback_color(colors, numbering, v))))
    return bits & edges


@logos.theorem
def coloring_respects_numbered_graph(order: Int, adjacency: Seq, parents: Seq,
                                     numbering: Seq, colors: Seq, size: Int):
    """Pull back any proper parent coloring along a numbering that preserves every edge."""
    return chain(_numbered_vertices(order, numbering, size),
                 _numbered_edges(order, adjacency, parents, numbering),
                 _proper_coloring(parents, size, colors),
                 _original_coloring(order, adjacency, numbering, colors))


@coloring_respects_numbered_graph.proof
def prove_coloring_respects_numbered_graph(p, order, adjacency, parents, numbering, colors, size):
    numbered = p.assume(_numbered_vertices(order, numbering, size))
    preserves = p.assume(_numbered_edges(order, adjacency, parents, numbering))
    valid = p.assume(_proper_coloring(parents, size, colors))
    bits = p.apply(_pullback_bits, order, numbering, colors, size, numbered, valid.right().left())
    edges = p.apply(_pullback_edges, order, adjacency, parents, numbering, colors, size, numbered,
                    preserves, valid.right().right())
    return p.and_intro(bits, edges)



def _coloring_with_numbering(order, adjacency, numbering, size):
    return exists(Seq, lambda colors: (length(colors) == size) &
                  _original_coloring(order, adjacency, numbering, colors))


@logos.theorem
def _package_original_coloring(order: Int, adjacency: Seq, parents: Seq,
                                numbering: Seq, size: Int):
    return chain(_numbered_vertices(order, numbering, size),
                 _numbered_edges(order, adjacency, parents, numbering),
                 forall(Seq, lambda colors: _proper_coloring(parents, size, colors) >>
                        _coloring_with_numbering(order, adjacency, numbering, size)))


@_package_original_coloring.proof
def _prove_package_original_coloring(p, order, adjacency, parents, numbering, size):
    numbered = p.assume(_numbered_vertices(order, numbering, size))
    preserves = p.assume(_numbered_edges(order, adjacency, parents, numbering))
    with p.fix("colors") as witness:
        colors = witness.variable
        proper = p.assume(_proper_coloring(parents, size, colors))
        pullback = p.apply(coloring_respects_numbered_graph, order, adjacency, parents,
                           numbering, colors, size, numbered, preserves, proper)
        witness.finish(p.witness(colors, p.and_intro(proper.left(), pullback)))
    return witness.result


@logos.theorem
def color_graph_with_parent_numbering(order: Int, adjacency: Seq, parents: Seq, numbering: Seq):
    """Construct parent-indexed colors. The color of u is colors[numbering[u]]."""
    size = length(parents)
    return chain(length(adjacency) == order * order, length(numbering) == order,
                 _parents_before_children(parents), ~(size < 1),
                 _numbered_vertices(order, numbering, size),
                 _numbered_edges(order, adjacency, parents, numbering),
                 _coloring_with_numbering(order, adjacency, numbering, size))


@color_graph_with_parent_numbering.proof
def prove_color_graph_with_parent_numbering(p, order, adjacency, parents, numbering):
    p.assume(length(adjacency) == order * order)
    p.assume(length(numbering) == order)
    size = length(parents)
    parent_order = p.assume(_parents_before_children(parents))
    nonempty = p.assume(~(size < 1))
    numbered = p.assume(_numbered_vertices(order, numbering, size))
    preserves = p.assume(_numbered_edges(order, adjacency, parents, numbering))
    package = p.apply(_package_original_coloring, order, adjacency, parents, numbering,
                      size, numbered, preserves)
    return p.apply(_construct_parent_tree_prefix, parents, size, parent_order,
                   nonempty, p.linear(size <= size),
                   _coloring_with_numbering(order, adjacency, numbering, size), package)
