"""Finite directed graphs: search witnesses, exact replay and strict proof replay."""
from __future__ import annotations

import importlib.util
import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

import logos
from logos import LogosProofError
from logos.foundation_v2 import wire
from logos.foundation_v2.translate import _spine
from logos.domains.graphs import (
    DirectedGraph,
    GraphPath,
    Reachability,
    check_all,
    path_order_lemma,
)

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "book" / "examples" / "graph_reachability.py"
DRIVER = ROOT / "book" / "examples" / "demo_graph_reachability.py"
CHECKER = shutil.which("logos")
needs_checker = pytest.mark.skipif(
    CHECKER is None, reason="install the Rust logos checker"
)
ISOLATED = (
    subprocess.run(
        [sys.executable, "-I", "-c", "import logos"],
        capture_output=True,
    ).returncode
    == 0
)
needs_installed = pytest.mark.skipif(
    not ISOLATED, reason="run the demo with the wheel installed"
)

VERTICES = ("start", "left", "right", "goal", "island", "loop")
EDGES = (
    ("start", "left"),
    ("start", "right"),
    ("left", "goal"),
    ("right", "goal"),
    ("loop", "loop"),
)
RANKS = {"start": 0, "left": 1, "right": 1, "goal": 2, "island": 0, "loop": 0}


def example_graph() -> DirectedGraph:
    return DirectedGraph(VERTICES, EDGES, order=RANKS)


def without_loop() -> DirectedGraph:
    return DirectedGraph(
        VERTICES, tuple(edge for edge in EDGES if edge != ("loop", "loop")), order=RANKS
    )


def target_declaration(bundle):
    return next(item for item in bundle["declarations"] if item["id"] == bundle["target"])


def target_rows(artifact: bytes | str) -> list[dict]:
    """Flatten the submitted native conjunction without using the graph producer."""
    def view(node):
        head, args = _spine(node)
        name = head["id"]
        if name == "logic.Eq.0":
            return {"tag": "eq", "left": args[1], "right": args[2]}
        if name == "logic.Not.0":
            return {"tag": "not", "operand": view(args[0])}
        if name == "logic.False":
            return {"tag": "false"}
        tags = {"logic.And.0.0": "and", "logic.Or.0.0": "or", "logic.Implies.0.0": "implies"}
        return {"tag": tags[name], "left": view(args[0]), "right": view(args[1])}

    def leaves(node):
        if node["tag"] == "and":
            return leaves(node["left"]) + leaves(node["right"])
        return [node]

    return leaves(view(target_declaration(json.loads(artifact))["type"]))


def rebuild_without(artifact: bytes | str, index: int) -> bytes:
    """Keep the stamp and every other row, but drop one required target row."""
    bundle = json.loads(artifact)
    target = target_declaration(bundle)
    pair = wire.global_("logic.And.0.0")
    intro = wire.global_("logic.And.0.0.intro")

    def pairs(type_, proof):
        head, args = _spine(type_)
        if head != pair:
            return [(type_, proof)]
        constructor, values = _spine(proof)
        assert constructor == intro
        return pairs(args[0], values[2]) + pairs(args[1], values[3])

    def rebuild(rows):
        if len(rows) == 1:
            return rows[0]
        middle = len(rows) // 2
        left, right = rebuild(rows[:middle]), rebuild(rows[middle:])
        return wire.app(pair, left[0], right[0]), wire.app(intro, left[0], right[0], left[1], right[1])

    rows = pairs(target["type"], target["body"])
    del rows[index]
    target["type"], target["body"] = rebuild(rows)
    return json.dumps(bundle).encode()


def int_equality(node: dict) -> tuple[int, int]:
    def positive(term):
        head, args = _spine(term)
        if head["id"] == "Positive.more":
            return 8 * positive(args[1]) + int(args[0]["id"].split(".")[-1])
        return int(head["id"].removeprefix("Positive.last"))

    def integer(term):
        head, (magnitude,) = _spine(term)
        sign = head["id"]
        head, digits = _spine(magnitude)
        value = 0 if head["id"] == "Magnitude.zero" else positive(digits[0])
        return value if sign == "Int.nonneg" else -value - 1

    return integer(node["left"]), integer(node["right"])


def test_search_returns_shortest_paths_separators_and_zero_edge_self():
    graph = example_graph()
    assert graph.explain("start", "goal").path == GraphPath(("start", "left", "goal"))
    assert graph.explain("start", "start").path == GraphPath(("start",))
    assert graph.explain("start", "island").separator == frozenset(
        {"start", "left", "right", "goal"}
    )
    assert graph.explain("start", "loop").separator == frozenset(
        {"start", "left", "right", "goal"}
    )
    assert graph.explain("loop", "loop").path == GraphPath(("loop",))
    assert graph.explain("island", "island").path == GraphPath(("island",))


def test_replay_checks_exact_endpoints_membership_and_every_step():
    graph = example_graph()
    checked = graph.replay(
        GraphPath(("start", "right", "goal")), source="start", target="goal"
    )
    assert checked.vertices == ("start", "right", "goal")
    assert graph.replay(GraphPath(("start",)), source="start", target="start")

    cases = [
        (GraphPath(("wrong", "goal")), "starts at"),
        (GraphPath(("start", "left")), "ends at"),
        (GraphPath(("start", "goal")), "is not an edge"),
        (GraphPath(("start", "ghost", "goal")), "outside the universe"),
        (GraphPath(("start",)), "ends at"),
    ]
    for path, message in cases:
        with pytest.raises(ValueError, match=message):
            graph.replay(path, source="start", target="goal")

    with pytest.raises(ValueError, match="at least one vertex"):
        GraphPath(())
    with pytest.raises(ValueError, match="strings or tuples"):
        GraphPath(("start", 3))
    with pytest.raises(ValueError, match="expected a GraphPath"):
        graph.replay(("start", "goal"), source="start", target="goal")


def test_separator_requires_source_excludes_target_and_stays_closed():
    graph = example_graph()
    good = frozenset({"start", "left", "right", "goal"})
    assert graph.separates(good, source="start", target="island") == good
    for subset, message in (
        ({"left", "right", "goal"}, "does not contain the source"),
        ({"start", "left", "right", "goal", "island"}, "contains the target"),
        ({"start", "left", "right"}, "not closed"),
        ({"start", "ghost"}, "outside the universe"),
    ):
        with pytest.raises(ValueError, match=message):
            graph.separates(subset, source="start", target="island")


@needs_checker
def test_export_and_strict_replay_both_answers(tmp_path):
    graph = example_graph()
    for target in ("goal", "island", "start"):
        answer = graph.explain("start", target)
        path = tmp_path / f"{target}.logos"
        receipt = graph.export(answer, path)
        assert graph.verify(answer, path) == receipt
        checked = subprocess.run(
            [CHECKER, "check", "--strict", "--json", str(path)],
            capture_output=True,
            text=True,
            check=True,
        )
        assert json.loads(checked.stdout)["assumptions"] == []
        data = json.loads(
            subprocess.run(
                [CHECKER, "inspect", "--json", "--strict", str(path)],
                capture_output=True,
                text=True,
                check=True,
            ).stdout
        )
        assert data["status"] == "verified"
        assert data["assumptions"] == []
        assert json.loads(path.read_bytes())["format"] == wire.FORMAT


def test_export_refuses_an_omitted_successor_and_writes_nothing(tmp_path):
    graph = example_graph()
    bad = Reachability(
        "start", "island", separator=frozenset({"start", "left", "right"})
    )
    path = tmp_path / "not-closed.logos"
    with pytest.raises(ValueError, match="not closed"):
        graph.export(bad, path)
    assert not path.exists()


@needs_checker
def test_target_names_query_endpoints_and_actual_edge_membership(tmp_path):
    graph = DirectedGraph(("s", "m", "t"), (("s", "m"), ("m", "t")))
    path = tmp_path / "reachable.logos"
    graph.export(graph.explain("s", "t"), path)
    rows = target_rows(path.read_bytes())
    assert int_equality(rows[1]) == (1, 1)  # direction: reachable
    assert int_equality(rows[2]) == (0, 0)  # path start equals query start
    assert int_equality(rows[3]) == (2, 2)  # path end equals query target
    for row, matching, other, pair, wrong in (
        (rows[4], rows[4]["left"], rows[4]["right"], ((0, 0), (1, 1)), ((0, 1), (1, 2))),
        (rows[5], rows[5]["right"], rows[5]["left"], ((1, 1), (2, 2)), ((1, 0), (2, 1))),
    ):
        assert row["tag"] == "or"
        assert matching["tag"] == "and"
        assert other["tag"] == "and"
        assert int_equality(matching["left"]) == pair[0]
        assert int_equality(matching["right"]) == pair[1]
        assert int_equality(other["left"]) == wrong[0]
        assert int_equality(other["right"]) == wrong[1]

    zero = tmp_path / "zero.logos"
    graph.export(graph.explain("s", "s"), zero)
    zero_rows = target_rows(zero.read_bytes())
    assert [int_equality(row) for row in zero_rows[1:]] == [
        (1, 1), (0, 0), (0, 0), (0, 0)
    ]


@needs_checker
def test_unreachable_target_names_source_target_and_every_declared_edge(tmp_path):
    graph = DirectedGraph(
        ("s", "m", "t", "x"), (("s", "m"), ("m", "t"))
    )
    path = tmp_path / "unreachable.logos"
    graph.export(
        Reachability("s", "x", separator=frozenset({"s", "m", "t"})), path
    )
    rows = target_rows(path.read_bytes())
    assert int_equality(rows[1]) == (2, 2)  # direction: unreachable
    assert int_equality(rows[2]) == (0, 0)  # queried source is in the separator
    assert rows[3]["tag"] == "implies"  # queried target is outside the separator
    assert rows[3]["left"]["tag"] == "not"
    assert int_equality(rows[3]["left"]["operand"]) == (3, 3)
    assert rows[3]["right"]["tag"] == "false"
    assert int_equality(rows[4]) == (1, 1)
    assert int_equality(rows[5]) == (2, 2)
    for row, before, after in (
        (rows[6], (0, 0), (1, 1)),
        (rows[7], (1, 1), (2, 2)),
    ):
        assert row["tag"] == "implies"
        assert int_equality(row["left"]) == before
        assert int_equality(row["right"]) == after


@needs_checker
def test_a_removed_required_row_is_rejected_even_when_the_stamp_remains(tmp_path):
    graph = DirectedGraph(("s", "m", "t", "x"), (("s", "m"), ("m", "t")))
    answer = graph.explain("s", "x")
    path = tmp_path / "unreachable.logos"
    graph.export(answer, path)
    original = path.read_bytes()
    assert int_equality(target_rows(original)[3]["left"]["operand"]) == (3, 3)

    reduced = rebuild_without(original, 3)  # drop the target-exclusion row
    path.write_bytes(reduced)
    with pytest.raises(LogosProofError, match="does not match"):
        graph.verify(answer, path)
    # The reduced conjunction is a different, weaker theorem. Rust still
    # accepts it; only exact target reconstruction rejects the claim.
    checked = subprocess.run(
        [CHECKER, "check", "--strict", "--json", str(path)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert json.loads(checked.stdout)["assumptions"] == []

    small = DirectedGraph(("s", "m", "t"), (("s", "m"), ("m", "t")))
    reachable = small.explain("s", "t")
    reachable_path = tmp_path / "reachable.logos"
    small.export(reachable, reachable_path)
    assert target_rows(reachable_path.read_bytes())[4]["tag"] == "or"
    reachable_path.write_bytes(rebuild_without(reachable_path.read_bytes(), 4))
    with pytest.raises(LogosProofError, match="does not match"):
        small.verify(reachable, reachable_path)


@needs_checker
def test_exact_replay_rejects_changed_graph_query_direction_and_witness(tmp_path):
    graph = example_graph()
    answer = graph.explain("start", "goal")
    path = tmp_path / "goal.logos"
    graph.export(answer, path)

    changed = [
        (DirectedGraph(VERTICES, EDGES + (("island", "goal"),)), answer),
        (DirectedGraph(VERTICES, tuple(edge for edge in EDGES if edge != ("left", "goal"))), answer),
        (DirectedGraph(VERTICES, EDGES, order={state: 0 for state in VERTICES}), answer),
        (graph, graph.explain("start", "right")),
        (graph, graph.explain("start", "island")),
        (graph, graph.explain("left", "goal")),
        (graph, Reachability("start", "goal", path=GraphPath(("start", "right", "goal")))),
    ]
    for other, other_answer in changed:
        with pytest.raises(LogosProofError, match="does not match"):
            other.verify(other_answer, path)

    unreachable = graph.explain("start", "island")
    unreachable_path = tmp_path / "island.logos"
    graph.export(unreachable, unreachable_path)
    opened = DirectedGraph(VERTICES, EDGES + (("goal", "island"),))
    with pytest.raises(LogosProofError, match="does not match"):
        opened.verify(unreachable, unreachable_path)
    with pytest.raises(LogosProofError, match="does not match"):
        graph.verify(graph.explain("start", "loop"), unreachable_path)


@needs_checker
def test_closure_rows_cover_edges_outside_the_separator_too(tmp_path):
    graph = DirectedGraph(
        ("s", "m", "t", "x", "y"),
        (("s", "m"), ("x", "y"), ("x", "m")),
    )
    answer = Reachability("s", "t", separator=frozenset({"s", "m"}))
    path = tmp_path / "outside.logos"
    graph.export(answer, path)
    assert graph.verify(answer, path)
    rows = target_rows(path.read_bytes())
    # The two edges leaving x have a false premise, so their closure goals are
    # vacuous; Rust still checks the ground implication.
    assert rows[-2]["tag"] == "implies"
    assert rows[-2]["left"]["tag"] == "not"
    assert rows[-1]["right"]["tag"] == "false"
    checked = subprocess.run(
        [CHECKER, "check", "--strict", "--json", str(path)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert json.loads(checked.stdout)["assumptions"] == []


@needs_checker
def test_honest_path_and_separator_reject_a_mutated_graph(tmp_path):
    graph = example_graph()
    path_answer = graph.explain("start", "goal")
    separator_answer = graph.explain("start", "island")

    opened = DirectedGraph(VERTICES, EDGES + (("goal", "island"),))
    with pytest.raises((ValueError, LogosProofError)):
        opened.export(separator_answer, tmp_path / "opened.logos")
    assert not (tmp_path / "opened.logos").exists()

    missing = DirectedGraph(
        VERTICES, tuple(edge for edge in EDGES if edge != ("left", "goal"))
    )
    with pytest.raises((ValueError, LogosProofError)):
        missing.export(path_answer, tmp_path / "missing.logos")
    assert not (tmp_path / "missing.logos").exists()

    graph.export(path_answer, tmp_path / "honest.logos")
    assert (tmp_path / "honest.logos").exists()


@needs_checker
def test_tampered_target_and_custom_axioms_are_rejected(tmp_path):
    graph = example_graph()
    answer = graph.explain("start", "goal")
    path = tmp_path / "goal.logos"
    original = graph.export(answer, path).artifact

    bundle = json.loads(original)
    bundle["declarations"].append(wire.postulate("untrusted", wire.global_("Int"), "test mutation"))
    path.write_text(json.dumps(bundle))
    with pytest.raises(LogosProofError, match="zero custom axioms"):
        graph.verify(answer, path)

    bundle = json.loads(original)
    target = target_declaration(bundle)
    target["type"] = wire.universe(0)
    path.write_text(json.dumps(bundle))
    with pytest.raises(LogosProofError, match="does not match"):
        graph.verify(answer, path)

    bundle = json.loads(original)
    target_declaration(bundle)["body"] = {"tampered": True}
    path.write_text(json.dumps(bundle))
    with pytest.raises(LogosProofError, match="Rust logos check failed"):
        graph.verify(answer, path)

    path.write_bytes(b"{")
    with pytest.raises(LogosProofError, match="invalid finite graph certificate"):
        graph.verify(answer, path)


def test_cycles_isolated_vertices_and_every_branch_stay_closed():
    graph = example_graph()
    assert graph.explain("start", "loop").path is None
    assert "loop" not in graph.explain("start", "loop").separator
    assert graph.explain("loop", "loop").path == GraphPath(("loop",))

    isolated = DirectedGraph(("a", "b"), ())
    assert isolated.explain("a", "b").separator == frozenset({"a"})
    assert isolated.explain("b", "b").path == GraphPath(("b",))

    cycle = DirectedGraph(("a", "b", "c", "x"), (("a", "b"), ("b", "a"), ("b", "c")))
    assert cycle.replay(
        GraphPath(("a", "b", "a", "b", "c")), source="a", target="c"
    )
    assert cycle.explain("a", "x").separator == frozenset({"a", "b", "c"})

    branch = DirectedGraph(
        ("s", "left", "right", "goal", "outside"),
        (("s", "left"), ("s", "right"), ("left", "goal"), ("right", "goal")),
    )
    for subset in ({"s", "left", "goal"}, {"s", "left", "right"}):
        with pytest.raises(ValueError, match="not closed"):
            branch.separates(subset, source="s", target="outside")
    good = frozenset({"s", "left", "right", "goal"})
    assert branch.separates(good, source="s", target="outside") == good


def test_order_increases_and_the_graph_rejects_an_incomplete_order():
    graph = example_graph()
    assert graph.order_increases() is False
    assert without_loop().order_increases() is True
    with pytest.raises(ValueError, match="no vertex order"):
        DirectedGraph(("a",), ()).order_increases()
    with pytest.raises(ValueError, match="no rank"):
        DirectedGraph(("a", "b"), (), order={"a": 0})
    with pytest.raises(ValueError, match="outside the universe"):
        DirectedGraph(("a",), (), order={"a": 0, "b": 1})


@needs_checker
def test_path_order_lemma_is_checked_and_replays_strictly(tmp_path):
    assert check_all() == (path_order_lemma,)
    assert path_order_lemma.certified
    assert "## Reachable postulates\n\nNone." in path_order_lemma.inspect()
    path = tmp_path / "path-order.logos"
    logos.export_proof(path_order_lemma, path)
    checked = subprocess.run(
        [CHECKER, "check", "--strict", "--json", str(path)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert json.loads(checked.stdout)["assumptions"] == []
    inspected = json.loads(
        subprocess.run(
            [CHECKER, "inspect", "--json", "--strict", str(path)],
            capture_output=True,
            text=True,
            check=True,
        ).stdout
    )
    assert inspected["status"] == "verified"
    assert inspected["assumptions"] == []


def test_the_standalone_fixture_imports_and_answers_without_a_chapter():
    spec = importlib.util.spec_from_file_location("book_graph_reachability", EXAMPLE)
    module = importlib.util.module_from_spec(spec)
    sys.modules["book_graph_reachability"] = module
    spec.loader.exec_module(module)
    graph = module.example_graph()
    assert graph.explain(module.START, module.GOAL).path == GraphPath(
        (module.START, module.LEFT, module.GOAL)
    )
    assert graph.explain(module.START, module.ISLAND).separator == frozenset(
        {module.START, module.LEFT, module.RIGHT, module.GOAL}
    )


@needs_installed
@needs_checker
def test_standalone_demo_exports_and_replays_from_any_directory(tmp_path):
    shutil.copy2(EXAMPLE, tmp_path / EXAMPLE.name)
    shutil.copy2(DRIVER, tmp_path / DRIVER.name)

    def run(*args, check=True):
        return subprocess.run(
            [sys.executable, DRIVER.name, *args],
            cwd=tmp_path,
            capture_output=True,
            text=True,
            check=check,
        )

    explained = run("--explain")
    assert "goal: start -> left -> goal" in explained.stdout
    assert "island: no path" in explained.stdout

    reachable = tmp_path / "reachable.logos"
    unreachable = tmp_path / "unreachable.logos"
    run("--export-reachable", str(reachable))
    run("--verify-reachable", str(reachable))
    run("--export-unreachable", str(unreachable))
    run("--verify-unreachable", str(unreachable))
    for path in (reachable, unreachable):
        checked = subprocess.run(
            [CHECKER, "check", "--strict", "--json", str(path)],
            capture_output=True,
            text=True,
            check=True,
        )
        assert json.loads(checked.stdout)["assumptions"] == []

    mutant = run("--mutate")
    assert "island: start -> island" in mutant.stdout


@needs_checker
def test_graph_replay_binds_the_v2_definition_environment(tmp_path):
    graph = example_graph()
    answer = graph.explain("start", "island")
    path = tmp_path / "unreachable.logos"
    expected = graph.export(answer, path)
    legacy_statement, legacy_proof = graph._certificate(answer)
    path.write_bytes(logos.portable.artifact_bytes("finite_graph", legacy_statement, (), legacy_proof))
    assert graph.verify(answer, path) == expected

    bundle = json.loads(expected.artifact)
    implication = next(item for item in bundle["declarations"] if item["id"] == "logic.Implies.0.0")
    implication["body"] = wire.app(wire.lam(implication["type"], wire.var(0)), implication["body"])
    native = json.dumps(bundle).encode()
    assert logos.portable.verify_artifact(native, strict=True)
    path.write_bytes(native)
    with pytest.raises(LogosProofError, match="does not match"):
        graph.verify(answer, path)
