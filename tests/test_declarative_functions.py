"""Declarative ``@logos.function`` contracts and independently checked calls.

These tests run against the installed wheel and the Rust checker, like the book
tests. They keep the small example first, then the guarded caller, then the
binary search, and exercise the refusals: unsupported syntax at decoration,
clause scope and sort errors, a missing guard at a call, and forged, stale,
missing, mismatched or cyclic callee artifacts.
"""
from __future__ import annotations

import importlib.util
import json
import shutil
import subprocess
import sys
import uuid
from pathlib import Path

import pytest

import logos
from logos.contracts import LogosContractError
from logos.portable import LogosProofError, verify_artifact

ROOT = Path(__file__).resolve().parents[1]
CALLS = ROOT / "book" / "examples" / "declarative_calls.py"
BINARY = ROOT / "book" / "examples" / "binary_search.py"
CHECKER = shutil.which("logos")
requires_checker = pytest.mark.skipif(CHECKER is None, reason="install the Rust logos CLI")


def load(path: Path, name: str | None = None):
    module_name = name or f"decl_{uuid.uuid4().hex}"
    spec = importlib.util.spec_from_file_location(module_name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module


def write_module(tmp_path: Path, text: str, name: str | None = None):
    module_name = name or f"decl_{uuid.uuid4().hex}"
    path = tmp_path / f"{module_name}.py"
    path.write_text(text, encoding="utf-8")
    return load(path, module_name), path


def check_strict(path: Path) -> subprocess.CompletedProcess:
    return subprocess.run(
        [CHECKER, "check", "--strict", str(path)],
        capture_output=True,
        text=True,
        check=False,
    )


@requires_checker
def test_the_small_example_checks_and_replays_strictly(tmp_path):
    module = load(CALLS)
    module.first.check()
    module.first_or_zero.check()
    assert module.first.certified
    assert module.first_or_zero.certified
    assert list(module.first.program.obligations) == ["read0", "main"]
    assert list(module.first_or_zero.program.obligations) == [
        "call0.requires.nonempty",
        "main",
    ]
    assert [clause.name for clause in module.first_or_zero.clauses()] == [
        "zero_or_first",
        "exact_first_or_zero",
    ]
    certificate = tmp_path / "first_or_zero.logos"
    receipt = logos.export_proof(module.first_or_zero, certificate)
    assert json.loads(receipt.artifact)["format"] == "logos-program-receipt-v2"
    assert module.first_or_zero.verify(certificate) == receipt
    result = subprocess.run(
        [sys.executable, "-m", "logos", "check", "--strict", str(certificate)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    assert "verified archived obligations" in result.stdout
    assert "live source was not revalidated" in result.stdout


def test_the_decorator_returns_the_original_function():
    module = load(CALLS)
    assert module.first is module.__dict__["first"]
    assert not hasattr(module.first, "__wrapped__")
    assert module.first([7]) == 7
    with pytest.raises(IndexError):
        module.first([])
    assert module.first_or_zero([]) == 0
    assert module.first_or_zero([9, 8]) == 9


def test_unsupported_body_syntax_is_rejected_at_decoration(tmp_path):
    text = (
        "import logos\n"
        "\n"
        "@logos.function\n"
        "def append_one(xs: list[int]) -> int:\n"
        "    xs.append(1)\n"
        "    return 0\n"
    )
    with pytest.raises(LogosContractError) as caught:
        write_module(tmp_path, text)
    message = str(caught.value)
    assert "append_one" in message
    assert ":5:" in message
    assert "unsupported statement" in message

    loop = (
        "import logos\n"
        "\n"
        "@logos.function\n"
        "def first(xs: list[int]) -> int:\n"
        "    for value in xs:\n"
        "        return value\n"
        "    return 0\n"
    )
    with pytest.raises(LogosContractError) as caught:
        write_module(tmp_path, loop)
    assert ":5:" in str(caught.value)
    assert "For" in str(caught.value)


def test_clause_scope_and_sort_are_validated(tmp_path):
    base = (
        "import logos\n"
        "\n"
        "@logos.function\n"
        "def first(xs: list[int]) -> int:\n"
        "    return xs[0]\n"
        "\n"
    )
    cases = {
        "unknown name": (
            "@first.requires\n"
            "def bad(xs, low):\n"
            "    return 0 <= low\n"
        ),
        "result outside ensures": (
            "@first.requires\n"
            "def bad(xs, *, result):\n"
            "    return result == 0\n"
        ),
        "wrong sort": (
            "@first.requires\n"
            "def bad(xs):\n"
            "    return 1\n"
        ),
        "manual symbol": (
            "from logos.expr import Var\n"
            "@first.requires\n"
            "def bad(xs):\n"
            "    return 0 < Var('xs', int)\n"
        ),
        "invariant without loop": (
            "@first.invariant\n"
            "def bad(xs):\n"
            "    return logos.sorted(xs)\n"
        ),
    }
    for label, clause in cases.items():
        with pytest.raises(LogosContractError) as caught:
            write_module(tmp_path, base + clause)
        message = str(caught.value)
        assert "bad" in message, label
        assert __import__("re").search(r":\d+:", message), (label, message)
        assert "declares no while loop" in message or "not available" in message or "not a declared" in message or "Logos expression" in message or "must be" in message, (label, message)


@requires_checker
def test_the_missing_guard_names_the_call_line_callee_clause_and_need(tmp_path):
    source = CALLS.read_text(encoding="utf-8")
    broken = source + (
        "\n\n@logos.function\n"
        "def unguarded(xs: list[int]) -> int:\n"
        "    return first(xs)\n"
        "\n"
        "@unguarded.ensures\n"
        "def zero_or_first_unguarded(xs, *, result):\n"
        "    return (result == 0) | (result == logos.nth(xs, 0))\n"
    )
    module, _ = write_module(tmp_path, broken)
    with pytest.raises(LogosContractError) as caught:
        module.unguarded.check()
    message = str(caught.value)
    assert "calls 'first'" in message
    assert "'nonempty'" in message
    assert "0 < len(xs)" in message
    assert "line " in message
    assert not module.unguarded.certified


@requires_checker
def test_forged_missing_mismatched_and_cyclic_callees_are_rejected(tmp_path):
    module = load(CALLS)
    module.first_or_zero.check()
    certificate = tmp_path / "caller.logos"
    logos.export_proof(module.first_or_zero, certificate)
    data = json.loads(certificate.read_text(encoding="utf-8"))
    assert data["format"] == "logos-program-receipt-v2"
    callee, caller = data["programs"]
    assert callee["source_ref"] != caller["source_ref"]
    assert data["root"] == caller["source_ref"]
    assert [entry["name"] for entry in callee["obligations"]] == ["read0", "main"]
    assert [entry["name"] for entry in caller["obligations"]] == [
        "call0.requires.nonempty",
        "main",
    ]

    # A forged judgment is refused when the archived obligation is replayed.
    forged = json.loads(certificate.read_text(encoding="utf-8"))
    forged["programs"][0]["obligations"][0]["judgment"]["target"] = "forged"
    path = tmp_path / "forged.logos"
    path.write_text(json.dumps(forged), encoding="utf-8")
    with pytest.raises(LogosProofError, match="differs|target"):
        verify_artifact(path.read_bytes(), strict=True)

    # Dropping the callee leaves live source uncovered by the receipt.
    missing = json.loads(certificate.read_text(encoding="utf-8"))
    missing["programs"] = [caller]
    path = tmp_path / "missing.logos"
    path.write_text(json.dumps(missing), encoding="utf-8")
    with pytest.raises(LogosContractError, match="does not cover exactly"):
        module.first_or_zero.verify(path)

    # A caller obligation carrying the callee artifact names the wrong target.
    mismatched = json.loads(certificate.read_text(encoding="utf-8"))
    mismatched["programs"][1]["obligations"][0] = mismatched["programs"][0]["obligations"][0]
    path = tmp_path / "mismatched.logos"
    path.write_text(json.dumps(mismatched), encoding="utf-8")
    with pytest.raises(LogosContractError, match="differs from regenerated source|does not cover"):
        module.first_or_zero.verify(path)

    # A receipt has no call graph, so these are association failures, not
    # cycle rejection: rows must be unique and ordered callees first, root
    # last. They are checked detached, without any live source.
    duplicate = json.loads(certificate.read_text(encoding="utf-8"))
    duplicate["programs"].append(callee)
    path = tmp_path / "duplicate.logos"
    path.write_text(json.dumps(duplicate), encoding="utf-8")
    with pytest.raises(LogosProofError, match="duplicate or invalid source reference"):
        verify_artifact(path.read_bytes(), strict=True)

    reordered = json.loads(certificate.read_text(encoding="utf-8"))
    reordered["programs"] = [caller, callee]
    path = tmp_path / "reordered.logos"
    path.write_text(json.dumps(reordered), encoding="utf-8")
    with pytest.raises(LogosProofError, match="root is not the last program"):
        verify_artifact(path.read_bytes(), strict=True)

    # A genuine source call cycle is refused while the source is constructed.
    # The fragment only calls functions already declared with @logos.function,
    # so neither mutual nor self recursion can be imported. Loops with a
    # variant remain the supported recursion; test_loop_contract_* checks one.
    cycle = (
        "import logos\n"
        "\n"
        "@logos.function\n"
        "def ping(x: int) -> int:\n"
        "    return pong(x)\n"
        "\n"
        "@logos.function\n"
        "def pong(x: int) -> int:\n"
        "    return ping(x)\n"
    )
    with pytest.raises(LogosContractError) as caught:
        write_module(tmp_path, cycle)
    assert "'ping' calls 'pong', which is not declared" in str(caught.value)

    recursive = (
        "import logos\n"
        "\n"
        "@logos.function\n"
        "def forever(x: int) -> int:\n"
        "    return forever(x)\n"
    )
    with pytest.raises(LogosContractError) as caught:
        write_module(tmp_path, recursive)
    assert "'forever' calls 'forever', which is not declared" in str(caught.value)

    # The old v1 program archive implied a call graph, where a cycle was
    # expressible. Public ingestion refuses it on both paths: detached replay
    # requires the explicit source function, and a source-bound replay refuses
    # it because the archive does not match the frozen source rows.
    legacy = {
        "format": "logos-proof-v1",
        "theory": "logos-core-v1",
        "declarations": [],
        "functions": [],
        "programs": [{"id": "p0", "calls": ["p0"]}],
        "custom_axioms": [],
        "lemmas": [],
        "annotations": {},
        "target": {"tag": "false"},
        "proof": {"tag": "program_ref", "id": "p0"},
    }
    archive = json.dumps(legacy).encode("utf-8")
    with pytest.raises(LogosProofError, match="requires its explicit source function"):
        verify_artifact(archive, strict=True)
    with pytest.raises(LogosProofError, match="could not replay source-bound legacy program"):
        verify_artifact(archive, source=module.first_or_zero)


@requires_checker
def test_source_and_callee_binding_changes_are_refused(tmp_path):
    source = CALLS.read_text(encoding="utf-8")
    module, path = write_module(tmp_path, source)
    module.first_or_zero.check()
    assert module.first_or_zero.certified

    path.write_text(source.replace("return xs[0]", "return xs[-1]"), encoding="utf-8")
    with pytest.raises(LogosProofError) as caught:
        module.first_or_zero.inspect()
    assert "changed" in str(caught.value) or "no current" in str(caught.value)


@requires_checker
def test_a_clause_change_after_check_is_refused(tmp_path):
    source = CALLS.read_text(encoding="utf-8")
    module, path = write_module(tmp_path, source)
    module.first_or_zero.check()
    path.write_text(
        source.replace("return 0 < logos.length(xs)", "return 1 < logos.length(xs)"),
        encoding="utf-8",
    )
    with pytest.raises(LogosProofError) as caught:
        module.first_or_zero.inspect()
    assert "changed" in str(caught.value) or "no current" in str(caught.value)


def test_calls_to_undeclared_functions_are_refused(tmp_path):
    text = (
        "import logos\n"
        "\n"
        "def helper(x: int) -> int:\n"
        "    return x\n"
        "\n"
        "@logos.function\n"
        "def uses(x: int) -> int:\n"
        "    return helper(x)\n"
    )
    with pytest.raises(LogosContractError) as caught:
        write_module(tmp_path, text)
    assert "helper" in str(caught.value)
    assert "not declared with @logos.function" in str(caught.value)


@requires_checker
def test_rebinding_the_callee_is_refused(tmp_path):
    module, _ = write_module(tmp_path, CALLS.read_text(encoding="utf-8"))
    module.first_or_zero.check()
    module.first = lambda xs: 0
    with pytest.raises(LogosContractError) as caught:
        module.first_or_zero.check()
    assert "was rebound" in str(caught.value)


@requires_checker
def test_a_literal_true_clause_is_a_real_trivial_precondition(tmp_path):
    text = (
        "import logos\n"
        "\n"
        "@logos.function\n"
        "def identity(x: int) -> int:\n"
        "    return x\n"
        "\n"
        "@identity.requires\n"
        "def anything(x):\n"
        "    return True\n"
        "\n"
        "@identity.ensures\n"
        "def same(x, *, result):\n"
        "    return result == x\n"
    )
    module, _ = write_module(tmp_path, text)
    module.identity.check()
    assert module.identity.certified
    assert "read0" not in module.identity.program.obligations


@requires_checker
def test_the_binary_search_exercise_has_a_checked_solution(tmp_path):
    text = (
        "import logos\n"
        "\n"
        "@logos.function\n"
        "def find(xs: list[int], target: int) -> int:\n"
        "    i = 0\n"
        "    answer = -1\n"
        "    while i < len(xs):\n"
        "        if xs[i] == target:\n"
        "            answer = i\n"
        "            i = len(xs)\n"
        "        else:\n"
        "            i = i + 1\n"
        "    return answer\n"
        "\n"
        "@find.invariant\n"
        "def bounds(xs, *, i):\n"
        "    return (0 <= i) & (i <= logos.length(xs))\n"
        "\n"
        "@find.invariant\n"
        "def answer_or_searching(xs, target, *, i, answer):\n"
        "    return (answer == -1) | (\n"
        "        (0 <= answer) & (answer < i)\n"
        "        & (logos.nth(xs, answer) == target)\n"
        "    )\n"
        "\n"
        "@find.decreases\n"
        "def remaining(xs, *, i):\n"
        "    return logos.length(xs) - i\n"
        "\n"
        "@find.ensures\n"
        "def found_is_an_occurrence(xs, target, *, result):\n"
        "    return (result == -1) | (\n"
        "        (0 <= result) & (result < logos.length(xs))\n"
        "        & (logos.nth(xs, result) == target)\n"
        "    )\n"
    )
    module, _ = write_module(tmp_path, text)
    module.find.check()
    assert module.find.certified
    assert "loop0.preserve.answer_or_searching" in module.find.program.obligations
    assert module.find([2, 4, 8], 8) == 2
    assert module.find([2, 4, 8], 6) == -1


@requires_checker
def test_binary_search_named_clauses_and_runtime_counterexample(tmp_path):
    module = load(BINARY)
    module.binary_search.check()
    assert module.binary_search.certified
    obligations = list(module.binary_search.program.obligations)
    for expected in (
        "loop0.preserve.bounds",
        "loop0.preserve.keeps_order",
        "loop0.preserve.below_cut",
        "loop0.preserve.above_cut",
        "loop0.preserve.answer_or_searching",
        "loop0.variant_decreases.remaining",
    ):
        assert expected in obligations
    reading = module.binary_search.inspect()
    for name in ("bounds", "keeps_order", "below_cut", "above_cut", "remaining"):
        assert name in reading
    certificate = tmp_path / "binary_search.logos"
    logos.export_proof(module.binary_search, certificate)
    result = check_strict(certificate)
    assert result.returncode == 0, result.stderr
    assert "Verified with 0 custom axioms" in result.stdout
    example = [2, 0, 1]
    assert module.binary_search(example, 2) == -1
    assert 2 in example


@requires_checker
@pytest.mark.parametrize(
    "old, new, expected",
    [
        (
            "mid = (low + high) // 2",
            "mid = (low + high + 1) // 2",
            "loop0.preserve",
        ),
        ("& (low <= high)", "& (low < high)", "high < high"),
        (
            "@binary_search.requires\ndef ordered(xs):\n    return logos.sorted(xs)",
            "@binary_search.requires\ndef ordered(xs):\n    return 0 <= logos.length(xs)",
            "main: no proof found for sorted(xs)",
        ),
    ],
)
def test_binary_search_negative_controls(tmp_path, old, new, expected):
    source = BINARY.read_text(encoding="utf-8")
    assert old in source
    module, _ = write_module(tmp_path, source.replace(old, new, 1))
    with pytest.raises(LogosContractError) as caught:
        module.binary_search.check()
    assert expected in str(caught.value), str(caught.value)[:600]
    assert not module.binary_search.certified
