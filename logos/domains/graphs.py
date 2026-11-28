"""Finite directed graphs with checked reachability and separation witnesses.

A graph is an explicit vertex list and an explicit edge set.  ``explain``
answers one source-target query with a breadth-first search: either a shortest
path or the set of vertices reachable from the source.  A path is checked
against the exact endpoints and every successive edge.  A separator is checked
to contain the source, exclude the target and stay closed under every outgoing
edge.

Both answers become portable evidence.  The target is a conjunction of the
model fingerprint, a direction tag and the ground rows for the witness.  Exact
replay rebuilds that target from the graph, the query and the claimed answer,
then asks the released Rust checker to verify the bytes with zero custom
axioms.  The finite table machinery is the one used by
``logos.domains.transition_systems``; this module adds no core law and no
proof-format tag.

The optional vertex order is data, not a new rule.  ``order_increases`` checks
that every edge strictly raises the declared rank.  The checked
``path_order_lemma`` composes two such edges with the existing ``lt_trans``
order law.  Repeating it along a longer path is the usual induction; general
cycle theory and temporal liveness are deliberately outside this module.
"""
from __future__ import annotations

from collections import deque
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
from types import MappingProxyType

import logos
from logos import Int
from logos.expr import And, Eq, Expr, Implies, Lit, Or
from logos.kernel import (
    AndIntro,
    ExFalso,
    HypRef,
    ImpliesIntro,
    NotElim,
    OrIntroL,
    OrIntroR,
    ProofTerm,
    Refl,
)
from logos.portable import LogosProofError, ProofReceipt, artifact_bytes, verify_artifact

from .transition_systems import FiniteTransitionSystem, State, _conjunction, _ground

FORMAT = "finite-directed-graph-v1"


@dataclass(frozen=True)
class GraphPath:
    """A nonempty vertex sequence; each consecutive pair is one directed edge."""

    vertices: tuple[State, ...]

    def __post_init__(self):
        if not isinstance(self.vertices, tuple) or not self.vertices:
            raise ValueError("a graph path needs at least one vertex")
        if any(
            not isinstance(vertex, str)
            and not (
                isinstance(vertex, tuple)
                and all(isinstance(part, str) for part in vertex)
            )
            for vertex in self.vertices
        ):
            raise ValueError("path vertices must be strings or tuples of strings")


@dataclass(frozen=True)
class Reachability:
    """One source-target answer: a path when reachable, a separator otherwise."""

    source: State
    target: State
    path: GraphPath | None = None
    separator: frozenset[State] | None = None

    def __post_init__(self):
        if (self.path is None) == (self.separator is None):
            raise ValueError(
                "a reachability answer needs exactly one of a path or a separator"
            )
        if self.separator is not None and not isinstance(self.separator, frozenset):
            object.__setattr__(self, "separator", frozenset(self.separator))
        if self.path is not None and (
            self.path.vertices[0] != self.source
            or self.path.vertices[-1] != self.target
        ):
            raise ValueError("path endpoints do not match the query")


@dataclass(frozen=True, init=False)
class DirectedGraph:
    """An explicit finite directed graph with an optional vertex order.

    ``vertices`` is the complete universe and ``edges`` lists every directed
    edge.  A state is a string or a tuple of strings, the same shape accepted
    by ``FiniteTransitionSystem``.  ``order`` maps every vertex to an integer
    rank when the order invariant is part of the model.
    """

    vertices: tuple[State, ...]
    edges: frozenset[tuple[State, State]]
    order: Mapping[State, int] | None

    def __init__(
        self,
        vertices: Iterable[State],
        edges: Iterable[tuple[State, State]],
        *,
        order: Mapping[State, int] | None = None,
    ):
        system = FiniteTransitionSystem(
            vertices, (), {"edge": edges}, lambda state: True
        )
        states = system.universe
        relation = system.transitions["edge"]
        object.__setattr__(self, "vertices", states)
        object.__setattr__(self, "edges", relation)

        if order is None:
            ranks = None
        else:
            supplied = dict(order)
            missing = [state for state in states if state not in supplied]
            extra = [state for state in supplied if state not in states]
            if missing:
                raise ValueError(f"the order has no rank for {missing[0]!r}")
            if extra:
                raise ValueError(f"the order ranks a vertex outside the universe: {extra[0]!r}")
            if any(type(rank) is not int for rank in supplied.values()):
                raise ValueError("every vertex rank must be an integer")
            ranks = {state: supplied[state] for state in states}
        object.__setattr__(self, "order", None if ranks is None else MappingProxyType(ranks))

        index = {state: number for number, state in enumerate(states)}
        outgoing = {state: [] for state in states}
        for source, target in sorted(relation, key=lambda edge: (index[edge[0]], index[edge[1]])):
            outgoing[source].append(target)
        object.__setattr__(self, "_index", MappingProxyType(index))
        object.__setattr__(
            self, "_outgoing", MappingProxyType({state: tuple(targets) for state, targets in outgoing.items()})
        )

    def _vertex(self, vertex: State, role: str = "vertex") -> State:
        if vertex not in self._index:
            raise ValueError(f"{role} {vertex!r} is outside the universe")
        return vertex

    def outgoing(self, vertex: State) -> tuple[State, ...]:
        """The declared successors of a vertex, in universe order."""
        self._vertex(vertex)
        return self._outgoing[vertex]

    def replay(self, path: GraphPath, *, source: State, target: State) -> GraphPath:
        """Require a path with exact endpoints and legal successive edges.

        A one-vertex path is legal exactly when ``source == target``, so the
        zero-edge path proves that a vertex reaches itself.
        """
        if not isinstance(path, GraphPath):
            raise ValueError("expected a GraphPath")
        self._vertex(source, "source")
        self._vertex(target, "target")
        if path.vertices[0] != source:
            raise ValueError(f"path starts at {path.vertices[0]!r}, not {source!r}")
        if path.vertices[-1] != target:
            raise ValueError(f"path ends at {path.vertices[-1]!r}, not {target!r}")
        for number, vertex in enumerate(path.vertices, 1):
            if vertex not in self._index:
                raise ValueError(f"path vertex {number} {vertex!r} is outside the universe")
        for number, (before, after) in enumerate(
            zip(path.vertices, path.vertices[1:]), 1
        ):
            if (before, after) not in self.edges:
                raise ValueError(f"path step {number} {before!r} -> {after!r} is not an edge")
        return path

    def separates(
        self, subset: Iterable[State], *, source: State, target: State
    ) -> frozenset[State]:
        """Require a vertex subset that contains the source, excludes the target
        and is closed under every outgoing edge."""
        self._vertex(source, "source")
        self._vertex(target, "target")
        states = frozenset(subset)
        unknown = [state for state in states if state not in self._index]
        if unknown:
            raise ValueError(f"separator vertex {unknown[0]!r} is outside the universe")
        if source not in states:
            raise ValueError(f"separator does not contain the source {source!r}")
        if target in states:
            raise ValueError(f"separator contains the target {target!r}")
        for state in self.vertices:
            if state not in states:
                continue
            for successor in self._outgoing[state]:
                if successor not in states:
                    raise ValueError(
                        f"separator is not closed: {state!r} -> {successor!r} leaves the subset"
                    )
        return states

    def explain(self, source: State, target: State) -> Reachability:
        """Search from source to target and return a path or a separator."""
        self._vertex(source, "source")
        self._vertex(target, "target")
        if source == target:
            return Reachability(source, target, path=GraphPath((source,)))

        parent: dict[State, State | None] = {source: None}
        queue = deque([source])
        while queue:
            state = queue.popleft()
            for successor in self._outgoing[state]:
                if successor in parent:
                    continue
                parent[successor] = state
                if successor == target:
                    vertices = [target]
                    while parent[vertices[-1]] is not None:
                        vertices.append(parent[vertices[-1]])
                    vertices.reverse()
                    return Reachability(source, target, path=GraphPath(tuple(vertices)))
                queue.append(successor)
        return Reachability(source, target, separator=frozenset(parent))

    def order_increases(self) -> bool:
        """Whether every edge strictly increases the declared vertex order."""
        if self.order is None:
            raise ValueError("this graph has no vertex order")
        return all(self.order[before] < self.order[after] for before, after in self.edges)

    def export(self, answer: Reachability, path: str | Path) -> ProofReceipt:
        """Check the answer, verify its evidence with Rust, then write it."""
        statement, proof = self._certificate(answer)
        receipt = verify_artifact(
            artifact_bytes("finite_graph", statement, (), proof), strict=True
        )
        Path(path).write_bytes(receipt.artifact)
        return receipt

    def verify(self, answer: Reachability, path: str | Path) -> ProofReceipt:
        """Rebuild the exact target from this graph and answer, then strict-replay."""
        try:
            statement, _ = self._statement(answer)
        except (ValueError, LogosProofError) as error:
            raise LogosProofError(
                "certificate statement does not match the graph, query, direction or witness"
            ) from error
        expected = json.loads(
            artifact_bytes("finite_graph", statement, (), Refl(Lit(0)))
        )
        artifact = Path(path).read_bytes()
        try:
            bundle = json.loads(artifact)
        except (ValueError, UnicodeError) as error:
            raise LogosProofError("invalid finite graph certificate") from error
        if not isinstance(bundle, dict) or bundle.get("target") != expected["target"]:
            raise LogosProofError(
                "certificate statement does not match the graph, query, direction or witness"
            )
        if bundle.get("custom_axioms") != []:
            raise LogosProofError("finite graph certificates require zero custom axioms")
        return verify_artifact(artifact, strict=True)

    def _statement(self, answer: Reachability) -> tuple[Expr, ProofTerm]:
        return self._certificate(answer, prove=False)

    def _certificate(
        self, answer: Reachability, *, prove: bool = True
    ) -> tuple[Expr, ProofTerm]:
        if not isinstance(answer, Reachability):
            raise ValueError("expected a Reachability answer")
        self._vertex(answer.source, "source")
        self._vertex(answer.target, "target")

        edge_indices = sorted(
            (self._index[before], self._index[after]) for before, after in self.edges
        )

        if answer.path is not None:
            direction = "reachable"
            self.replay(answer.path, source=answer.source, target=answer.target)
            witness = [self._index[vertex] for vertex in answer.path.vertices]
            start, end = witness[0], witness[-1]
            query_start, query_end = self._index[answer.source], self._index[answer.target]
            rows: list[tuple[Expr, ProofTerm]] = [
                (Eq(Lit(1), Lit(1)), Refl(Lit(1))),
                _endpoint(start, query_start, "start"),
                _endpoint(end, query_end, "target"),
            ]
            if len(witness) == 1:
                rows.append(_same_endpoints(query_start, query_end))
            for before, after in zip(witness, witness[1:]):
                rows.append(_edge_membership(before, after, edge_indices))
        else:
            direction = "unreachable"
            states = self.separates(answer.separator, source=answer.source, target=answer.target)
            inside = {self._index[state] for state in states}
            witness = sorted(inside)
            source_index = self._index[answer.source]
            target_index = self._index[answer.target]
            rows = [
                (Eq(Lit(2), Lit(2)), Refl(Lit(2))),
                _membership(source_index),
                _target_excluded(target_index, target_index in inside),
            ]
            for state in self.vertices:
                index = self._index[state]
                if state in states and index != source_index:
                    rows.append(_membership(index))
            for before, after in edge_indices:
                rows.append(
                    _closure(before, after, before in inside, after in inside)
                )

        manifest = [
            FORMAT,
            self.vertices,
            sorted((self._index[a], self._index[b]) for a, b in self.edges),
            None
            if self.order is None
            else sorted((self._index[state], rank) for state, rank in self.order.items()),
            direction,
            answer.source,
            answer.target,
            witness,
        ]
        stamp = Lit(
            int.from_bytes(
                sha256(
                    json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode("ascii")
                ).digest(),
                "big",
            )
        )
        rows.insert(0, (Eq(stamp, stamp), Refl(stamp)))
        if not prove:
            rows = [(statement, Refl(Lit(0))) for statement, _ in rows]
        return _conjunction(rows)


def _membership(index: int) -> tuple[Expr, ProofTerm]:
    return _ground(index, True), Refl(Lit(index))


def _endpoint(index: int, query: int, role: str) -> tuple[Expr, ProofTerm]:
    if index != query:
        raise LogosProofError(f"path {role} does not match the query")
    return Eq(Lit(index), Lit(query)), Refl(Lit(query))


def _same_endpoints(source: int, target: int) -> tuple[Expr, ProofTerm]:
    if source != target:
        raise LogosProofError("a zero-edge path needs the same source and target")
    return Eq(Lit(source), Lit(target)), Refl(Lit(source))


def _target_excluded(index: int, inside: bool) -> tuple[Expr, ProofTerm]:
    if inside:
        raise LogosProofError("separator contains the target")
    premise = _ground(index, False)
    assumption = HypRef("target")
    return Implies(premise, Lit(False)), ImpliesIntro(
        premise, "target", NotElim(assumption, Refl(Lit(index)))
    )


def _closure(
    before: int, after: int, source_inside: bool, target_inside: bool
) -> tuple[Expr, ProofTerm]:
    if source_inside and not target_inside:
        raise LogosProofError(
            f"separator is not closed: vertex {before} has successor {after} outside the subset"
        )
    premise = _ground(before, source_inside)
    conclusion = _ground(after, True) if target_inside else Lit(False)
    if source_inside:
        body = Refl(Lit(after))
    else:
        body = ExFalso(NotElim(HypRef("closure"), Refl(Lit(before))), conclusion)
    return Implies(premise, conclusion), ImpliesIntro(premise, "closure", body)


def _edge_membership(
    before: int, after: int, edges: list[tuple[int, int]]
) -> tuple[Expr, ProofTerm]:
    matching = next(
        (index for index, edge in enumerate(edges) if edge == (before, after)), None
    )
    if matching is None:
        raise LogosProofError(
            f"path step {before} -> {after} is not a declared edge"
        )
    statements = [
        And(Eq(Lit(before), Lit(source)), Eq(Lit(after), Lit(target)))
        for source, target in edges
    ]

    def tree(low: int, high: int) -> Expr:
        if high - low == 1:
            return statements[low]
        middle = (low + high) // 2
        return Or(tree(low, middle), tree(middle, high))

    def proof(low: int, high: int) -> ProofTerm:
        if high - low == 1:
            return AndIntro(Refl(Lit(before)), Refl(Lit(after)))
        middle = (low + high) // 2
        if matching < middle:
            return OrIntroL(proof(low, middle), tree(middle, high))
        return OrIntroR(tree(low, middle), proof(middle, high))

    return tree(0, len(edges)), proof(0, len(edges))


@logos.theorem
def path_order_lemma(start: Int, middle: Int, end: Int):
    """Two edges that each raise the vertex order leave the start below the end."""
    return ((start < middle) & (middle < end)) >> (start < end)


@path_order_lemma.proof
def prove_path_order_lemma(p, start, middle, end):
    """Compose the two strict inequalities with the existing transitivity law."""
    edges = p.assume((start < middle) & (middle < end))
    return p.order(
        "lt_trans", start, middle, end, using=[edges.left(), edges.right()]
    )


def check_all():
    """Check the path-order lemma with the installed Rust verifier."""
    logos.check(path_order_lemma)
    return (path_order_lemma,)
