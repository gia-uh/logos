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
