"""Render the English book from the installed wheel and the Rust checker.

Each chapter is a native Scriptorium page: it runs its Python blocks directly.
The tests copy one chapter into a temporary directory so the renderer imports
the installed wheel, never the repository checkout.
"""
from __future__ import annotations

from html import unescape
import os
import re
import shutil
import subprocess
import sys
import textwrap
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
BOOK = ROOT / "book"
CHAPTERS = BOOK / "chapters"
DOMAIN = ROOT / "logos" / "domains" / "number_theory.py"
SCRIPTORIUM = shutil.which("scriptorium")
CHECKER = shutil.which("logos")

pytestmark = pytest.mark.skipif(
    SCRIPTORIUM is None or CHECKER is None,
    reason="install Scriptorium and the Rust logos checker to render the book",
)

ORDER = [
    "00-introduction.md",
    "01-quick-start.md",
    "02-first-proof.md",
    "03-conjunction.md",
    "04-cases.md",
    "05-witnesses.md",
    "06-definitions.md",
    "07-parity.md",
    "08-neighbours.md",
    "09-factorial.md",
    "10-least-prime.md",
    "11-euclid.md",
    "12-binary-search.md",
    "13-production-contract.md",
    "13a-two-client-lock.md",
    "13b-bounded-response.md",
    "13c-reachability.md",
    "14-developer-guide.md",
    "15-api-reference.md",
]

EXPECTED = {
    "00-introduction.md": ["trusted", "Rust checker"],
    "01-quick-start.md": ["checked: True"],
    "02-first-proof.md": ["Checked proof", "Author's commentary (not checked)", "Uses zero custom axioms."],
    "03-conjunction.md": ["and_swap: True", "and_regroup: True"],
    "04-cases.md": [
        "dilemma: True",
        "or_elim_negation: True",
        "no_contradiction: True",
        "zero_not_positive: True",
    ],
    "05-witnesses.md": ["even_sum: True", "even_multiple: True", "pair_witness: True"],
    "06-definitions.md": [
        '<section class="proof">',
        "Uses zero custom axioms.",
        "This uses the earlier checked lemma.",
        "The conclusion follows from (73).",
        "divides_cube: True",
        "divides_square_through: True",
        "divides_product: True",
    ],
    "07-parity.md": [
        "even_sum: True",
        "odd_successor: True",
        "divides_mul: True",
        "even_triple: True",
        "even_times_integer: True",
        "even_plus_odd: True",
    ],
    "08-neighbours.md": [
        "common_divisor: True",
        "not_dvd_one: True",
        "common_divisor_not_above_one: True",
        "divides_difference: True",
        "no_common_divisor_above_one: True",
    ],
    "09-factorial.md": [
        "factorial_positive: True",
        "factorial_above_one: True",
        "factorial_dvd: True",
        "factorial exercises: True True",
    ],
    "10-least-prime.md": [
        "least_prime_divisor: True", "least: 7", "integer gap: True", "least above: True",
    ],
    "11-euclid.md": ["euclid: True", "certificate: euclid.logos", "two more primes: True"],
    "12-binary-search.md": [
        "first: True",
        "first_or_zero: True",
        "claims: zero_or_first, exact_first_or_zero",
        "call0.requires.nonempty",
        "certificate: first_or_zero.logos",
        "binary_search: True",
        "certificate: binary_search.logos",
        "-1 True",
    ],
    "13-production-contract.md": [
        "adapt_bias_nonnegative: True",
        "certificate: adapt.logos",
        "obligations: loop0.preserve",
    ],
    "13a-two-client-lock.md": [
        "Candidate states: 12", "Both inside is a candidate: True",
        "Exact lock certificate verified.", "Correct model rejects: illegal step 2",
        "Handoff solution certificate verified.", "failed closure under",
    ],
    "13b-bounded-response.md": [
        "all-prefixes: strict proof verified", "complete-trace: strict proof verified",
        "Recorded missing acknowledgement verified", "Universal claim fails on the waiting branch",
        "Boundary predictions verified: (False, True, False)",
    ],
    "13c-reachability.md": [
        "goal path: start",
        "island separator:",
        "reachable verified:",
        "unreachable verified:",
        "path_order_lemma: True",
        "old separator rejected:",
        "closure failure:",
        "ranked edges increase: True",
    ],
    "14-developer-guide.md": [
        "overlap_self: True",
        "common_point_by_tactic: True",
        "interval: no linear certificate for",
        "zero custom axioms: True",
        "certificate: intervals.logos",
    ],
    "15-api-reference.md": [
        "Existential lookup",
        "Tactic witness certified",
        "Proof-context witness and existential fact certified",
        "Theorem",
        "export_proof",
    ],
}

LESSONS = ORDER[3:-1]


def environment() -> dict[str, str]:
    env = dict(os.environ)
    env["PATH"] = os.pathsep.join(
        [str(Path(CHECKER).parent), str(Path(sys.executable).parent), env.get("PATH", "")]
    )
    return env


def render(tmp_path: Path, name: str, text: str | None = None):
    source = (CHAPTERS / name).read_text(encoding="utf-8")
    page = tmp_path / name
    page.write_text(source if text is None else text, encoding="utf-8")
    output = tmp_path / f"{page.stem}.html"
    result = subprocess.run(
        [SCRIPTORIUM, "render", page.name, "--html", "-o", str(output)],
        cwd=tmp_path,
        env=environment(),
        capture_output=True,
        text=True,
        check=False,
    )
    html = output.read_text(encoding="utf-8") if output.exists() else ""
    return result, html


@pytest.mark.parametrize("name", ORDER)
def test_each_chapter_renders_without_a_traceback(tmp_path, name):
    source = (CHAPTERS / name).read_text(encoding="utf-8")
    assert "from subprocess import" not in source, f"{name} runs a shell instead of the package"
    for workaround in (
        "BINARY_SEARCH =",
        "PUNYCODE_ADAPT =",
        "importlib.util",
        "tempfile",
        "spec_from_file_location",
        "write_text(",
    ):
        assert workaround not in source, f"{name} hides the executable source behind {workaround!r}"

    result, html = render(tmp_path, name)
    assert result.returncode == 0, result.stderr
    assert html, result.stderr
    assert "Traceback (most recent call last)" not in html
    for marker in EXPECTED[name]:
        assert marker in html, (name, marker)


def test_the_project_lists_every_chapter_in_order():
    config = (BOOK / "scriptorium.yaml").read_text(encoding="utf-8")
    listed = re.findall(r"^\s*-\s+chapters/([\w.-]+)$", config, re.M)
    assert listed == ORDER
    assert "format: docs" in config
    assert "format: pdf" in config
    assert "dir: site" in config


@pytest.mark.parametrize("name", ["00-introduction.md", "01-quick-start.md"] + LESSONS)
def test_the_chapter_states_what_the_reader_needs(name):
    source = (CHAPTERS / name).read_text(encoding="utf-8")
    if name == "00-introduction.md":
        assert "## Scope" in source
        assert "## What the trusted checker owns" in source
    elif name == "01-quick-start.md":
        assert "**Prerequisites.**" in source
        assert "**Outcomes.**" in source
        assert "cargo install" in source
        assert "compose.check()" in source
    elif name == "12-binary-search.md":
        # This lesson opens on a concrete search and defers every definition to
        # the point where the proof needs it, so it has no prerequisites block.
        assert source.startswith("---\ntheme: book\n")
        assert "You search for 6 in `[2, 4, 8, 11, 13]`." in source
        assert "**Prerequisites.**" not in source
    else:
        assert "**Prerequisites.**" in source
        assert "**Outcomes.**" in source


@pytest.mark.parametrize("name", LESSONS)
def test_each_lesson_has_a_diagnostic_and_an_exit_exercise(name):
    source = (CHAPTERS / name).read_text(encoding="utf-8")
    if name == "12-binary-search.md":
        assert "## Tell a broken algorithm from a broken argument" in source
        assert "logos.contracts.LogosContractError" in source
        assert "Then write and check the contract for a smaller scan." in source
    else:
        assert "## When a step fails" in source
        assert "## Exit exercise" in source


def test_quick_start_reports_a_real_receipt(tmp_path):
    result, html = render(tmp_path, "01-quick-start.md")
    assert result.returncode == 0, result.stderr
    assert re.search(r"artifact: [0-9a-f]{16}", html)
    assert "installed Rust logos checker not found on PATH" in html


def test_conjunction_names_the_goal_and_the_evidence(tmp_path):
    source = (CHAPTERS / "03-conjunction.md").read_text(encoding="utf-8")
    broken = source.replace(
        "    return p.and_intro(q_fact, p_fact)",
        "    return both",
        1,
    )
    _, html = render(tmp_path, "03-conjunction.md", broken)
    assert "the returned evidence does not prove the current goal" in html
    assert "expected goal: Q &amp; P" in html
    assert "got: P &amp; Q" in html


def test_cases_reports_the_unfinished_branch(tmp_path):
    source = (CHAPTERS / "04-cases.md").read_text(encoding="utf-8")
    broken = source.replace(
        "            cases.finish(p.apply(from_p, p_case))",
        "            cases.finish(p_case)",
        1,
    )
    _, html = render(tmp_path, "04-cases.md", broken)
    assert "the evidence does not prove the expected statement" in html
    assert "expected: R" in html
    assert "got: P" in html


def test_witnesses_report_the_instantiated_predicate(tmp_path):
    source = (CHAPTERS / "05-witnesses.md").read_text(encoding="utf-8")
    broken = source.replace(
        "    return p.witness(i + j, sum_eq)",
        "    return p.witness(i + j + 1, sum_eq)",
        1,
    )
    _, html = render(tmp_path, "05-witnesses.md", broken)
    assert "the evidence does not prove the instantiated existential predicate" in html


def execution_errors(html: str) -> str:
    return unescape("\n".join(re.findall(r'<span class="stderr">(.*?)</span>', html, re.S)))


@pytest.mark.parametrize(
    "name, original, returned, theorem, expected, got",
    [
        (
            "06-definitions.md",
            "return p.apply(chain, p.and_intro(multiple, square))",
            "return chain",
            "divides_square_of_multiple",
            "exists k:Int. b * b = a * k",
            "exists k:Int. b = a * k & exists k:Int. b * b = b * k"
            " >> exists k:Int. b * b = a * k",
        ),
        (
            "07-parity.md",
            "return p.witness(i + j, total)",
            "return total",
            "even_sum",
            "exists k:Int. a + b = 2 * k",
            "a + b = 2 * (k + k1)",
        ),
    ],
)
def test_continued_proof_reports_returned_evidence(
    tmp_path, name, original, returned, theorem, expected, got
):
    source = (CHAPTERS / name).read_text(encoding="utf-8")
    assert source.count(f"    {original}\n") == 1
    broken = source.replace(f"    {original}\n", f"    {returned}\n", 1)
    _, html = render(tmp_path, name, broken)
    errors = execution_errors(html)
    assert (
        f"AuthoringFailure: Theorem '{theorem}': "
        "the returned evidence does not prove the current goal\n"
    ) in errors
    assert f"expected goal: {expected}\n" in errors
    assert f"got: {got}\n" in errors
    assert "failing source:" not in errors
    assert "related authored lines:" not in errors
    assert "UnboundLocalError" not in errors

    result, html = render(tmp_path, name)
    assert result.returncode == 0, result.stderr
    assert not execution_errors(html)
    assert f"{theorem}: True" in html


def test_definitions_report_the_lemma_premise(tmp_path):
    source = (CHAPTERS / "06-definitions.md").read_text(encoding="utf-8")
    broken = source.replace(
        "    return p.apply(chain, p.and_intro(multiple, square))",
        "    return p.apply(chain, p.and_intro(square, multiple))",
        1,
    )
    _, html = render(tmp_path, "06-definitions.md", broken)
    errors = execution_errors(html)
    assert "does not prove the antecedent needed by fact" in errors
    assert "expected: exists k:Int. b = a * k & exists k:Int. b * b = b * k" in errors
    assert "got: exists k:Int. b * b = b * k & divides(a, b)" in errors


SOURCE_REF = re.compile(
    r"<!-- source: ([\w-]+) -->\s*\n```python[^\n]*\n(.*?)\n```", re.S
)


def domain_snippets() -> dict[str, str]:
    found: dict[str, list[str]] = {}
    current: str | None = None
    for line in DOMAIN.read_text(encoding="utf-8").splitlines():
        start = re.match(r"^# --8<-- \[start:([\w-]+)\]$", line.strip())
        end = re.match(r"^# --8<-- \[end:([\w-]+)\]$", line.strip())
        if start:
            current = start.group(1)
            found[current] = []
            continue
        if end:
            current = None
            continue
        if current is not None:
            found[current].append(line)
    return {name: "\n".join(body).strip("\n") for name, body in found.items()}


@pytest.mark.parametrize("name", [chapter for chapter in ORDER if chapter < "14"])
def test_quoted_number_theory_snippets_match_the_module(name):
    source = (CHAPTERS / name).read_text(encoding="utf-8")
    quoted = SOURCE_REF.findall(source)
    library = domain_snippets()
    for snippet, text in quoted:
        assert snippet in library, (name, snippet)
        assert textwrap.dedent(text).strip() == textwrap.dedent(library[snippet]).strip(), (
            name,
            snippet,
        )


@pytest.mark.parametrize("name", ORDER[9:12])
def test_number_theory_lesson_modules_match_the_chapters(name):
    subprocess.run(
        [SCRIPTORIUM, "tangle", "--test", f"chapters/{name}"],
        cwd=BOOK,
        env=environment(),
        check=True,
    )


def test_euclid_chapter_exports_a_strict_certificate(tmp_path):
    result, html = render(tmp_path, "11-euclid.md")
    assert result.returncode == 0, result.stderr
    assert "euclid: True" in html
    proof = re.search(r'<section class="proof">(.*?)</section>', html, re.S)
    assert proof
    assert "Checked proof" in proof[1]
    assert "Uses zero custom axioms." in proof[1]
    assert 'id="what-the-reader-should-be-able-to-check"' in html
    conclusion = re.search(r"The conclusion follows from \((\d+)\)", proof[1])
    assert conclusion
    steps = [int(n) for n in re.findall(r"<strong>\((\d+)\)</strong>", proof[1])]
    assert steps == list(range(1, int(conclusion[1]) + 1))
    for filename, statement in [
        ("euclid.logos", "euclid"),
        ("two-more-primes.logos", "two_more_primes"),
    ]:
        checked = subprocess.run(
            [CHECKER, "check", "--strict", filename],
            cwd=tmp_path,
            capture_output=True,
            text=True,
            check=True,
        )
        assert "Verified with 0 custom axioms" in checked.stdout
        assert statement in checked.stdout


@pytest.mark.parametrize("candidate", ["f", "f + 2"])
def test_euclid_chapter_rejects_a_nonconsecutive_candidate(tmp_path, candidate):
    source = (CHAPTERS / "11-euclid.md").read_text(encoding="utf-8")
    assert source.count("    m = f + 1") == 1
    broken = source.replace("    m = f + 1", f"    m = {candidate}", 1)
    _, html = render(tmp_path, "11-euclid.md", broken)
    assert not (tmp_path / "euclid.logos").exists()
    output = re.search(r'<pre class="output error">(.*?)</pre>', html, re.S)
    assert output
    diagnostic = unescape(output[1])
    assert "needed by common_divisor" in diagnostic
    factorial = "exists k:Int. factorial(n) = q * k"
    successor = "exists k:Int. factorial(n) + 1 = q * k"
    other = "exists k:Int. factorial(n) + 2 = q * k" if candidate.endswith("2") else factorial
    assert f"expected: {factorial} & {successor}" in diagnostic
    assert f"got: {factorial} & {other}" in diagnostic
    assert "failing source: divides_one = p.apply(common_divisor, q, f, neighbors)" in diagnostic


def test_parity_reports_the_wrong_witness(tmp_path):
    source = (CHAPTERS / "07-parity.md").read_text(encoding="utf-8")
    assert source.count("    return p.witness(i + j, total)") == 1
    broken = source.replace("    return p.witness(i + j, total)", "    return p.witness(i, total)", 1)
    _, html = render(tmp_path, "07-parity.md", broken)
    errors = execution_errors(html)
    assert "the evidence does not prove the instantiated existential predicate" in errors
    assert "expected: a + b = 2 * k" in errors
    assert "got: a + b = 2 * (k + k1)" in errors
    assert "obtained: a = 2 * k" in errors
    assert "obtained: b = 2 * k1" in errors


def test_lock_chapter_matches_standalone_model_and_checks_handoff(tmp_path):
    result, html = render(tmp_path, "13a-two-client-lock.md")
    assert result.returncode == 0, result.stderr
    assert "Handoff solution certificate verified." in html
    for filename in ("two-client-lock.logos", "handoff-solution.logos"):
        checked = subprocess.run(
            [CHECKER, "check", "--strict", filename], cwd=tmp_path,
            env=environment(), capture_output=True, text=True, check=True,
        )
        assert "Verified with 0 custom axioms" in checked.stdout
    subprocess.run(
        [sys.executable, "-I", str(ROOT / "examples" / "two_client_lock.py"),
         "--verify", "two-client-lock.logos"],
        cwd=tmp_path, env=environment(), check=True,
    )
    assert not (tmp_path / "invalid-lock.logos").exists()
    assert not (tmp_path / "invalid-handoff.logos").exists()


def test_temporal_lesson_matches_installed_example_and_checks_predictions(tmp_path):
    name = "13b-bounded-response.md"
    result, html = render(tmp_path, name)
    assert result.returncode == 0, result.stderr
    assert "Boundary predictions verified: (False, True, False)" in html
    subprocess.run(
        [sys.executable, "-I", str(ROOT / "examples" / "request_ack.py"), "replay", str(tmp_path)],
        cwd=tmp_path, env=environment(), check=True,
    )
    assert not (tmp_path / "invalid-mutant.logos").exists()
    source = (CHAPTERS / name).read_text(encoding="utf-8")
    wrong = source.replace("predictions = (False, True, False)", "predictions = (True, True, False)")
    _, broken_html = render(tmp_path, name, wrong)
    assert "recorded trace has the opposite truth value" in broken_html
