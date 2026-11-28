---
theme: book
title: What Can You Reach?
stem: what-can-you-reach
---

# What Can You Reach?

## Why an edge-closed set contains the whole path

Let a directed graph have any vertex set, let \(S\) be a set of its vertices,
and take a finite path from \(u\) to \(v\). Assume that each directed edge
out of \(S\) leads back into \(S\), and that \(u \in S\). Then \(v \in S\).
A path can repeat vertices. A one-vertex path has zero edges.

Logos represents the relevant part of the graph by a numbered adjacency
matrix and \(S\) by a membership sequence. A slot with value `1` denotes an
edge or a member. For a path in any graph, including an infinite one, take the
finite set of distinct vertices occurring in the path and number them. Keep
all directed edges between those vertices and intersect \(S\) with the numbered
vertex set. Every path edge survives and closure is inherited from \(S\).
Membership at either endpoint has the same meaning before and after numbering.

The theorem takes the adjacency matrix, the membership sequence and the
nonempty vertex sequence as parameters. It proves membership at any in-range
endpoint of a prefix. The induction starts at index zero, where membership
is given. At index \(k + 1\), the path hypothesis supplies the edge from
\(k\) and the induction hypothesis supplies membership at \(k\). Apply
closure to that edge and membership. Taking `end = length(path) - 1` gives
membership of the final vertex.

Here is the induction block from the Python proof. The facts named
`vertices`, `edges`, `closed` and `start` come from the theorem's premises.

```python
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
```

```python
from logos import check, export_proof
from logos.domains.graph_theory import path_membership_transport

check(path_membership_transport)
export_proof(path_membership_transport, "path-transport.logos")
```

```bash
logos check --strict path-transport.logos
```

## Color a tree by adding back its leaves

Here a tree is a nonempty finite simple undirected graph that is connected and
has no cycle. The singleton tree is allowed. Choose any root and number the
vertices with the root first and each parent before its children. The sequence
`parents` records the parent of each nonroot vertex. The root slot is unused.
Each edge is an unordered pair consisting of a nonroot vertex and its parent.

This presentation covers the stated convention. Connectedness gives a simple
path from the root to each vertex. Two distinct simple paths with the same
endpoints would contain a cycle between a divergence and a subsequent meeting,
so the root path is unique. For each nonroot vertex, choose its predecessor
on that path as its parent. Deleting any edge disconnects its two endpoints,
because another route between them would give a cycle. The endpoint on the
side away from the root therefore has the other endpoint as its parent.
Ordering vertices by increasing root distance, with arbitrary ties, gives
a bijection in which each parent precedes its child and every edge occurs.
Conversely, following decreasing parent indices reaches the root, and the
largest index on a cycle would have two smaller neighbors. Each nonroot vertex
has just one smaller neighbor, so the presentation is connected and acyclic.

`color_parent_tree_prefix` takes an arbitrary valid parent sequence and a
nonempty prefix length. Its witness is a sequence of colors of the same
length. The checked conclusion gives a bit at every vertex and different
colors at the two ends of every parent edge. For the base case, give the
lone root color `0`. In the step, take the old coloring, keep every old
entry, and append `1 - colors[parent]`. The last vertex in the new prefix
has only its parent as a neighbor in that prefix, so only that one edge
needs a new argument. The Python proof uses the old witness through a
continuation that extends the coloring before passing it on. Its final
derivation introduces the existential coloring witness in the normal way.

The extension itself builds the sequence and obtains both correctness
facts. `_append_bit` checks that appending a bit preserves the palette, and
`_append_leaf_edges` checks both the old edges and the new parent edge.

```python
bit = lit(1) - nth(colors, parent)
grown = _append(colors, bit)
lower = p.linear(lit(0) <= bit, using=[parent_color.right()])
upper = p.linear(bit <= 1, using=[parent_color.left()])
grown_bits = p.apply(_append_bit, colors, bit, bits, lower, upper)
grown_edges = p.apply(_append_leaf_edges, parents, colors, parent_order,
                      prefix_positive, grows, bits, edges)
```

The checked coverage proof starts with the usual tree hypotheses on the
numbered adjacency matrix. The matrix is symmetric and has no diagonal edge.
Connectedness means that every pair of vertices has a nonempty simple path,
including a one-vertex path when the endpoints coincide. Acyclicity rules out a
closing edge on any simple path with at least three vertices.

`tree_parent_numbering` starts with vertex zero numbered and every other vertex
unassigned. Its outer induction processes the original vertex indices. At
each step connectedness supplies a simple path from the root to the next
vertex. The inner induction walks that path. It keeps the existing numbering
if the next vertex already has a number. Otherwise it appends that vertex and
uses the preceding vertex on the path as its parent. To see why there cannot
be another old neighbor, join the two old neighbors by a path inside the
selected subtree. Adding the new vertex and closing the resulting path would
make a cycle. This proves that the new parent array covers every original edge
between selected vertices. The invariant also keeps paths within the selected
set, retains old selections, and bounds all assigned numbers.

```python
path, simple = p.obtain(p.apply(connected, 0, k, root, target))
# In the path induction, the preceding vertex has already been numbered.
# If the next vertex is fresh, this checked lemma extends the numbering.
attached = p.apply(_attach_numbered_vertex, order, adjacency, parents, mask,
                   parent, added, nonempty, tree, old.left(), parent_vertex,
                   added_vertex, selected_parent, fresh, edge)
```

When the outer induction reaches the graph's order, every original vertex
has a valid number and each original edge maps to a parent edge. The checked
coloring proof composes this numbering with the witness constructed by leaf
extension. The two sequences in the witness give the color of original vertex
`u` as `colors[numbering[u]]`.

```python
from logos import check, export_proof
from logos.domains.tree_coloring import tree_two_coloring

check(tree_two_coloring)
export_proof(tree_two_coloring, "tree-coloring.logos")
```

```bash
logos check --strict tree-coloring.logos
```

## Instance-specific example: a finite reachability query

The graph below has six vertices and five directed edges. Two questions have
answers of different shapes. Can the start reach the goal? If so, a path is
enough. Can the start reach the island? If not, a single path cannot show it,
because every path you try is merely one failed attempt. You need a set of
vertices that traps the search: it contains the start, excludes the island and
has no edge leaving it.

Breadth-first search answers both questions on the same graph. When it finds
the target it returns a shortest path. When it exhausts the graph it returns
exactly the vertices it visited, which is a closed set containing the start and
excluding the target. The chapter turns either answer into portable evidence
and checks it with the Rust verifier.

**Prerequisites.** Chapters 6 and 13: definitions, checked lemmas and the
difference between a Python search and a checked certificate.

**Outcomes.** You will declare explicit vertices and edges, ask one search for
both kinds of witness, replay a path and a closed separator, export and verify
both certificates, check a path-order lemma, and see a mutation that invalidates
an old answer.

## Choose the two witnesses before the code

Write down your answers before running anything.

1. Find a path from `start` to `goal`. There is more than one.
2. Find a set of vertices that contains `start`, does not contain `island` and
   contains every successor of every vertex in the set. The set proves that no
   legal path reaches `island`.

Check the second answer edge by edge. If a member has a successor outside the
set, the argument has a hole. Keep your two answers beside the code below and
compare them with what the search returns.

## The graph is an explicit table

The fixture declares the universe, the edge set and an optional rank for every
vertex. Nothing is inferred from a picture or from the edge list's order.

```python {export=examples/graph_reachability.py}
"""The explicit finite graph used by the reachability chapter.

The module is importable on its own and contains no prose-only setup.  The
chapter imports it as ``examples.graph_reachability``; the demo driver beside
it runs the same declarations from a checkout or an installed wheel.
"""
from logos.domains.graphs import DirectedGraph

START = "start"
LEFT = "left"
RIGHT = "right"
GOAL = "goal"
ISLAND = "island"
LOOP = "loop"

VERTICES = (START, LEFT, RIGHT, GOAL, ISLAND, LOOP)
EDGES = (
    (START, LEFT),
    (START, RIGHT),
    (LEFT, GOAL),
    (RIGHT, GOAL),
    (LOOP, LOOP),
)
RANKS = {START: 0, LEFT: 1, RIGHT: 1, GOAL: 2, ISLAND: 0, LOOP: 0}


def example_graph(*, route_to_island: bool = False) -> DirectedGraph:
    """Build the chapter graph, optionally opening a route to the island."""
    edges = EDGES + (((START, ISLAND),) if route_to_island else ())
    return DirectedGraph(VERTICES, edges, order=RANKS)


def ordered_graph() -> DirectedGraph:
    """The same vertices without the loop, where every edge raises the rank."""
    return DirectedGraph(
        VERTICES, tuple(edge for edge in EDGES if edge != (LOOP, LOOP)), order=RANKS
    )


def goal_answer(graph: DirectedGraph | None = None):
    """The search answer for the goal: a shortest path from the start."""
    return (graph or example_graph()).explain(START, GOAL)


def island_answer(graph: DirectedGraph | None = None):
    """The search answer for the island: a separating vertex subset."""
    return (graph or example_graph()).explain(START, ISLAND)
```

`DirectedGraph` rejects a duplicate vertex, an edge endpoint outside the
universe and an incomplete order. `GraphPath` is a nonempty tuple of vertices.
`Reachability` carries exactly one witness: a `path` for a reachable target or
a `separator` for an unreachable one.

## The search returns a witness

`explain` runs a breadth-first search in universe order. On the goal it returns
the three-vertex path through `left`; on the island it returns the visited set.
The isolated island is a declared vertex, so the separator can talk about it
even though no edge touches it. Breadth-first search happens to return a
shortest path here, but shortestness is not what the certificate proves. It
proves that the particular path it replayed exists. A longer legal path would
be a different certificate for the same query.

```python {run}
from examples.graph_reachability import (
    GOAL, ISLAND, LEFT, LOOP, START, example_graph, goal_answer, island_answer,
)

graph = example_graph()
goal = goal_answer(graph)
island = island_answer(graph)
print("goal path:", " -> ".join(goal.path.vertices))
print("island separator:", sorted(island.separator))
print("isolated island is declared:", ISLAND in graph.vertices)
print("loop reaches itself in zero edges:", graph.explain(LOOP, LOOP).path.vertices)
```

A zero-edge path is the one-vertex path `(vertex,)`. It is how the API states
that a vertex reaches itself. The loop vertex also has an explicit self-edge,
but the zero-edge answer is found before any edge is followed.

`replay` checks the claim the search made. It requires the exact source and
target, then checks every vertex and every successive pair.

```python {run continue}
from logos.domains.graphs import GraphPath

checked = graph.replay(goal.path, source=START, target=GOAL)
print("checked path:", " -> ".join(checked.vertices))
print("zero-edge self:", graph.replay(GraphPath((START,)), source=START, target=START))
for broken in (GraphPath((START, GOAL)), GraphPath((START, LEFT))):
    try:
        graph.replay(broken, source=START, target=GOAL)
    except ValueError as error:
        print("rejected:", error)
```

The first broken path skips the middle vertex, so its only step is not an edge.
The second reaches `left`, not `goal`, so it has the wrong endpoint even though
its step is legal.

## An unreachable answer is a closed set

`separates` checks the three conditions that make a separator an argument. It
does not search. It rejects a set that misses the start, includes the target or
leaves a successor outside.

```python {run continue}
closed = graph.separates(
    {"start", "left", "right", "goal"}, source=START, target=ISLAND
)
print("closed separator:", sorted(closed))
try:
    graph.separates({"start", "left", "right"}, source=START, target=ISLAND)
except ValueError as error:
    print("omitted successor:", error)
```

Why does closure prove unreachability? Start at any vertex in the set. The
first edge of a legal path stays inside the set, so the second vertex is inside,
and so on. Induction on the path length puts every vertex of the path inside the
set. The target is outside, so no path ends there. `separates` enforces
membership of the start, non-membership of the target and closure. The exported
target records the separator and one checked membership or closure row for each
finite premise.

## Export evidence that binds the claim

`export` builds a portable proof and refuses to write it unless the released
Rust checker verifies the exact bytes with zero custom axioms. `verify` rebuilds
the expected target from this graph, this query and this claimed witness before
replaying. That is why a self-consistent fingerprint alone cannot pass: the
target also contains a direction tag and the ground rows for every path step or
closure edge.

```python {run continue}
from pathlib import Path

reachable_file = Path("reachable.logos")
unreachable_file = Path("unreachable.logos")
graph.export(goal, reachable_file)
graph.export(island, unreachable_file)
print("reachable verified:", graph.verify(goal, reachable_file).artifact_sha256[:16])
print("unreachable verified:", graph.verify(island, unreachable_file).artifact_sha256[:16])
```

Replay either file without Python or the module:

```text
$ logos check --strict reachable.logos
Verified with 0 custom axioms
$ logos check --strict unreachable.logos
Verified with 0 custom axioms
```

The statement is a conjunction. The first row is the SHA-256 fingerprint of the
ordered universe, edge table, order (when present), direction, source, target
and witness. The second is a direction tag. The remaining rows are finite-table
obligations computed in Python and checked by Rust: endpoint equalities, actual
edge-membership disjunctions, source membership, target exclusion and a closure
implication for every declared edge. Rust checks each ground proposition in
turn. It does not rerun the search or compare shortest paths.

A changed graph, a changed source or target, a path instead of a separator, or
a different separator produces a different target, so `verify` rejects the old
file before the Rust checker sees it.

## The order invariant, checked once

The chapter graph is not acyclic: `loop` has a self-edge. Its ranks therefore
cannot strictly increase along every edge, and `order_increases` returns
`False`. Remove that one edge and the ranks do increase. `path_order_lemma`
composes two increasing edges with the existing `lt_trans` law; its proof
function `prove_path_order_lemma` uses no graph-specific rule.

```python {run continue}
from logos.domains.graphs import check_all, path_order_lemma
from examples.graph_reachability import ordered_graph

print("all edges raise the rank:", graph.order_increases())
print("without the loop:", ordered_graph().order_increases())
check_all()
print("path_order_lemma:", path_order_lemma.certified)
path_order_lemma.check()
print("uses zero custom axioms:", "Uses zero custom axioms." in path_order_lemma.inspect())
```

The old finite-graph chapter proved `edge(u, v) => u < v` by a case split over
its table and then applied `lt_trans` to a two-edge path. Here the per-edge
check is data (`order_increases`), and the composition is the same checked
order law. Repeating the lemma along a longer path is the usual induction.
General cycle theory and temporal liveness are a later milestone; this module
only decides finite reachability.

## A mutation that opens a route

Add the edge `start -> island`. The old separator is no longer closed, the old
certificate no longer matches, and the search now finds a path.

```python {run continue}
mutant = example_graph(route_to_island=True)
opened = mutant.explain(START, ISLAND)
print("mutant path:", " -> ".join(opened.path.vertices))
try:
    mutant.export(island, Path("stale-island.logos"))
except ValueError as error:
    print("old separator rejected:", error)
```

The failure is not a theorem about the island. It is the closure check finding
the edge `start -> island` and noticing that `island` is outside the old set.
The mutated graph needs a different answer, and the search supplies it.

## When a step fails

An omitted successor is the most common mistake. Suppose you keep
`{start, left, right}` and forget that both branches reach `goal`. The closure
obligation for `left -> goal` has a true membership premise and an outside
successor. `export` raises before writing anything.

```python {run continue}
from logos.domains.graphs import Reachability

bad = Reachability(
    START, ISLAND, separator=frozenset({"start", "left", "right"})
)
try:
    graph.export(bad, Path("not-closed.logos"))
except ValueError as error:
    print("closure failure:", error)
```

A malformed path fails for a different reason: `replay` names the first step or
endpoint that disagrees with the claim. A stale file fails at `verify` because
the target no longer matches. None of these failures proves the negation of the
claim; each says that this evidence does not establish this claim.

## What the certificate binds, and what it does not

The certificate binds one finite graph, one ordered vertex list, one source, one
target, one direction and one witness. It does not bind a drawing, a database or
a program that generated the edge table. The separator argument is a statement
about the finite model; it is not a statement that a real system cannot reach a
state. The search is a Python BFS, not a proof search. Its result becomes
trusted only after `export` verifies the portable bytes.

## Exit exercise

On this graph, which vertices are reachable from `a`?

```text
a -> b -> c -> b
d
```

1. Write a path from `a` to `c`, and a closed separator for `d`.
2. Explain why `c` cannot appear in a separator for `d` if `a` and `b` are in
   it.
3. Remove the edge `c -> b` and rank the four vertices so every remaining edge
   increases. Which of your two answers changes?

Fill in the declarations and check both witnesses. The solution builds the same
graph and a fresh ordered variant.

```python
from logos.domains.graphs import DirectedGraph

exercise = DirectedGraph(("a", "b", "c", "d"), [])
# Add the edges, ask explain for c and d, and replay both answers.
```

## Instructor solution

```python {run continue}
from logos.domains.graphs import DirectedGraph

exercise = DirectedGraph(
    ("a", "b", "c", "d"),
    [("a", "b"), ("b", "c"), ("c", "b")],
)
print("a to c:", " -> ".join(exercise.explain("a", "c").path.vertices))
print("a to d separator:", sorted(exercise.explain("a", "d").separator))
ranked = DirectedGraph(
    ("a", "b", "c", "d"),
    [("a", "b"), ("b", "c")],
    order={"a": 0, "b": 1, "c": 2, "d": 0},
)
print("ranked edges increase:", ranked.order_increases())
print("a to d still unreachable:", ranked.explain("a", "d").path is None)
```

The separator for `d` contains exactly the vertices reachable from `a`. Once
`c` is reachable it must be in the set, and closure then keeps `b` there too.
Deleting `c -> b` leaves the reachable set `{a, b, c}` and does not open a route
to `d`; the ranks only show that this acyclic version has no cycle.

## Apply the general theorems to finite data

The companion `general_graph_proofs.py` applies the transport theorem to the
whole fixture graph. It uses the separator supplied by the fixture as the
closed set, including the obligation for edges to vertices outside that set.
A second application uses the same theorem and graph for the one-vertex path
at the start. It also applies
the parent-tree theorem to a four-vertex tree and checks the returned colors
`(0, 1, 1, 0)` against each actual parent edge.

```bash
python book/examples/general_graph_proofs.py .
logos check --strict path-fixture.logos
logos check --strict path-singleton.logos
logos check --strict tree-fixture.logos
```

The one-vertex graph also applies the ordinary-tree theorem directly. Its
matrix has one zero entry and its only simple endpoint path has one vertex.

```bash
python book/examples/ordinary_tree_example.py ordinary-tree-singleton.logos
logos check --strict ordinary-tree-singleton.logos
```

The two-vertex example has one undirected edge. It applies the same ordinary
tree theorem and specializes the guarantee at the two endpoints, so the
verified conclusion explicitly says the endpoints have different colors.

```bash
python book/examples/ordinary_tree_edge.py ordinary-tree-edge.logos
logos check --strict ordinary-tree-edge.logos
```
