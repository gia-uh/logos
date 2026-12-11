"""The twelve core laws that v1 derives in Python.

Each lemma is closed with explicit quantification, checked by the Rust
checker, and cited through ``theorem_ref`` plus ``forall_elim``. No lemma uses
one of the twelve retired identifiers, directly or through a dependency.
"""
from __future__ import annotations

import json
import shutil
import subprocess

import pytest

import logos
from logos._core_derived import DERIVED_LAWS, _instance, _lemma
from logos.expr import Var
from logos.kernel import AxiomRef

CHECKER = shutil.which("logos")
requires_checker = pytest.mark.skipif(
    CHECKER is None, reason="install the Rust logos CLI"
)
RETIRED = frozenset(DERIVED_LAWS)


def _core_law_ids(node):
    if isinstance(node, dict):
        if node.get("tag") == "core_law":
            yield node["id"]
        for value in node.values():
            yield from _core_law_ids(value)
    elif isinstance(node, list):
        for item in node:
            yield from _core_law_ids(item)


@requires_checker
@pytest.mark.parametrize("name", DERIVED_LAWS)
def test_each_lemma_is_checked_without_a_retired_law(name, tmp_path):
    theorem = _lemma(name)
    assert theorem.certified

    artifact = tmp_path / f"derived_{name}.logos"
    logos.export_proof(theorem, artifact)
    data = json.loads(artifact.read_text())

    used = set(_core_law_ids(data["proof"]))
    for lemma in data.get("lemmas", []):
        used.update(_core_law_ids(lemma["proof"]))
    assert not (used & RETIRED), f"{name} still uses {sorted(used & RETIRED)}"

    checked = subprocess.run(
        [CHECKER, "check", "--strict", str(artifact)],
        capture_output=True,
        text=True,
    )
    assert checked.returncode == 0, checked.stderr
    assert "Verified with 0 custom axioms" in checked.stdout


@requires_checker
@pytest.mark.parametrize("name", DERIVED_LAWS)
def test_each_lemma_specializes_through_forall_elim(name):
    statement, proof = _instance(name)
    theorem = logos.Theorem(statement, name=f"instance_{name}")
    theorem.proof([lambda goal: proof])
    logos.check(theorem)
    assert theorem.certified


@requires_checker
def test_the_whole_bank_is_jointly_closed(tmp_path):
    # sorted_gap cites lt_neq, not_lt_le and lt_decidable; lt_decidable cites
    # lt_trans. The artifact's lemma closure is the widest single dependency
    # graph in the bank.
    artifact = tmp_path / "sorted_gap.logos"
    logos.export_proof(_lemma("sorted_gap"), artifact)
    data = json.loads(artifact.read_text())
    dependency_ids = {lemma["id"] for lemma in data.get("lemmas", [])}
    for name in ("derived_lt_neq", "derived_not_lt_le", "derived_lt_decidable"):
        assert name in dependency_ids
    used = set(_core_law_ids(data["proof"]))
    for lemma in data.get("lemmas", []):
        used.update(_core_law_ids(lemma["proof"]))
    assert not (used & RETIRED)


@requires_checker
def test_a_mutated_derived_statement_is_refused(tmp_path):
    theorem = _lemma("eq_symm")
    artifact = tmp_path / "mutated.logos"
    logos.export_proof(theorem, artifact)
    data = json.loads(artifact.read_text())
    consequent = data["target"]["body"]["body"]["right"]
    consequent["left"], consequent["right"] = consequent["right"], consequent["left"]
    artifact.write_text(json.dumps(data))
    checked = subprocess.run(
        [CHECKER, "check", "--strict", str(artifact)],
        capture_output=True,
        text=True,
    )
    assert checked.returncode != 0
    assert "proof conclusion mismatch" in checked.stderr

@requires_checker
def test_strict_rejects_a_custom_axiom(tmp_path):
    x = Var("x", int)
    invented = logos.axiom(x == x)
    theorem = logos.Theorem(x == x, name="uses_invented")
    theorem.proof([lambda goal: AxiomRef(invented)])
    logos.check(theorem)
    artifact = tmp_path / "uses_invented.logos"
    logos.export_proof(theorem, artifact)
    checked = subprocess.run(
        [CHECKER, "check", "--strict", str(artifact)],
        capture_output=True,
        text=True,
    )
    assert checked.returncode != 0
    assert "custom axioms are forbidden" in checked.stdout + checked.stderr
