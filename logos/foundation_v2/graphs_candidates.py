"""Provenance of the completed graph evidence pinned for migration.

The archived certificates are inputs to elaboration. Their digests confirm
which historical proof and target were supplied, independently of checking.
"""
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path


@dataclass(frozen=True)
class _GraphCandidate:
    filename: str
    source_revision: str
    source_path: str
    target_sha256: str
    artifact_sha256: str

    def _read_input(self, directory: Path) -> bytes:
        data = (directory / self.filename).read_bytes()
        if sha256(data).hexdigest() != self.artifact_sha256:
            raise ValueError(f"{self.filename}: frozen graph input digest differs")
        return data


_GRAPH_REVISION = "bc1972aeb6c3ea2f9a0c1b6e0d4b4f0a1adfcc46"
_EDGE_REVISION = "0743fe8cd545f251a297a67c2837df6570553bcc"
_APPLIED = "book/examples/general_graph_proofs.py"

GRAPH_CANDIDATES = (
    _GraphCandidate(
        "color_parent_tree_prefix.logos", _GRAPH_REVISION, "logos/domains/graph_theory.py",
        "5bf008feb5415f62069d84302c44213c3edc9d3de9d1c6eda7e7a500bb7f5cc4",
        "2ff126d2a4174c792fc3cbaefd95045ab474c6e4cc87c00c014490b4ee35a7b0",
    ),
    _GraphCandidate(
        "ordinary-tree-singleton.logos", _GRAPH_REVISION, "book/examples/ordinary_tree_example.py",
        "ab27fe9868e499dd95b55930b8705f34ead4577c30f70ad0a09473a5af77dc5f",
        "8daf376f750a0545589240a5780a1b89b99af4c7085622575e1292466d4a8caf",
    ),
    _GraphCandidate(
        "path-fixture.logos", _GRAPH_REVISION, _APPLIED,
        "ea92ed6b01969f9ff9c2a5576a3ff252d3289a81c4888318b410424f6d4ccf96",
        "222fb3c8f3561f880016cc70221b64632b2a562f05e070e8d8f086708c607df8",
    ),
    _GraphCandidate(
        "path-singleton.logos", _GRAPH_REVISION, "tests/test_graph_theory.py",
        "04ed3287f6b82fdf001c3674c39c4df679a9b3d7101422132b893497e435e0a3",
        "19882a737f811ec21f1177694dda721c457b7e02323d4cb8c4b01b22744493f3",
    ),
    _GraphCandidate(
        "path_membership_transport.logos", _GRAPH_REVISION, "logos/domains/graph_theory.py",
        "c0bbcdfa20cb6254f23b21b6cd45f40c7082bf4fe6e24eba8fcf9e36c07476d4",
        "93a5392c12c9c452cb155a695030edf0834b7e41f200c69fc8fa56df46b93b84",
    ),
    _GraphCandidate(
        "tree-fixture.logos", _GRAPH_REVISION, _APPLIED,
        "8456834525f95f732466f18848859e9db4903976e4a15f70a078991bcf76ad56",
        "63cfaf0b34535fa37b23c8c4806c86530b313a29ccd7eed0c7fd252c8d10cc4f",
    ),
    _GraphCandidate(
        "tree_parent_numbering.logos", _GRAPH_REVISION, "logos/domains/tree_coloring.py",
        "68829e0cf0f93f7078576d7207b90b0dca095b9187d37a6069dce562188f858c",
        "fcff9fb5f40f36b49e55a8fcc9a962b784d157382c9e246dab95efd39ec4c4ad",
    ),
    _GraphCandidate(
        "tree_two_coloring.logos", _GRAPH_REVISION, "logos/domains/tree_coloring.py",
        "903139b100b12ba108f5971dee54776adc14d1de795cc60c43e2f761de9a77e2",
        "f1ef6c083abba7938bbb9d104e31151ec85263e93c1c19f960e5063d3778b00a",
    ),
    _GraphCandidate(
        "ordinary-tree-edge.logos", _EDGE_REVISION, "book/examples/ordinary_tree_edge.py",
        "57c4424d06018ee603bcd0bcf5e680884dc5997840de407b48052fe32aec687e",
        "8791759c0015f18b525000a34174ab178a79b57fffba3fb25463d4ff06f15611",
    ),
)


def _path_membership_target() -> dict:
    """Regenerate the exact target authored in the reviewed graph candidate."""
    import json

    import logos
    from logos import Int, Seq, chain, forall, length, lit, nth
    from logos.kernel import Refl
    from logos.portable import artifact_bytes

    # Statement from 0743fe8:logos/domains/graph_theory.py. Keep the signed
    # endpoint, bounds, complete graph dimensions and edge-closure premise.
    def vertex(order, u):
        return (lit(0) <= u) & (u < order)

    def edge(order, adjacency, u, v):
        return nth(adjacency, u * order + v) == 1

    def member(subset, u):
        return nth(subset, u) == 1

    @logos.theorem
    def path_membership_transport(order: Int, adjacency: Seq, subset: Seq, path: Seq, end: Int):
        vertices = forall(Int, lambda i: (lit(0) <= i) >> (
            (i < length(path)) >> vertex(order, nth(path, i))))
        edges = forall(Int, lambda i: (lit(0) <= i) >> (
            (i + 1 < length(path)) >> edge(order, adjacency, nth(path, i), nth(path, i + 1))))
        closed = forall(Int, Int, lambda u, v: chain(
            vertex(order, u), vertex(order, v), edge(order, adjacency, u, v),
            member(subset, u), member(subset, v)))
        return chain(
            length(adjacency) == order * order,
            length(subset) == order,
            lit(0) < length(path),
            vertices,
            edges,
            closed,
            member(subset, nth(path, 0)),
            ~(end < 0),
            end < length(path),
            member(subset, nth(path, end)),
        )

    # Reuse only the syntax encoder. The dummy proof is never replayed.
    encoding = artifact_bytes(
        "path_membership_transport", path_membership_transport.statement, (), Refl(lit(0)),
    )
    return json.loads(encoding)["target"]
