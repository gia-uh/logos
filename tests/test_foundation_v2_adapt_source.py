"""Source-bound replay of the archived punycode adapt proof (frozen row 63)."""
from __future__ import annotations

import copy
from hashlib import sha256
import json
import os
from pathlib import Path

import pytest

from logos.__main__ import _explicit_source
from logos.foundation_v2 import program_adapt
from logos.foundation_v2.programs import _source_obligations
from logos.foundation_v2.program_adapt import (
    _audit_adapt, _check_strict_premise, _elaborate, _prepare, _replay_adapt,
    _strict_premise_evidence,
)
from logos.portable import LogosProofError, verify_artifact


ARCHIVE = os.environ.get("LOGOS_ADAPT_ARCHIVE")
CHECKER = os.environ.get("LOGOS_FOUNDATION_CHECKER")


def frozen_archive():
    if ARCHIVE is None:
        pytest.skip("set LOGOS_ADAPT_ARCHIVE to frozen row 63")
    return Path(ARCHIVE).read_bytes()


def adapt_function():
    from book.examples.punycode_adapt import adapt

    return adapt


def native(tmp_path):
    if CHECKER is None:
        pytest.skip("set LOGOS_FOUNDATION_CHECKER to the installed checker")
    return Path(CHECKER), tmp_path


@pytest.fixture
def checker(tmp_path):
    return native(tmp_path)


def test_archive_regenerates_the_exact_target_and_environment():
    theorem, archived, original = _prepare(adapt_function(), frozen_archive())
    assert theorem.name == "adapt_bias_nonnegative"
    assert original["name"] == theorem.name
    assert set(archived) == {
        "loop0.preserve", "loop0.exit", "loop0.variant_nonnegative",
        "loop0.variant_decreases", "main",
    }
    # _prepare already compared the regenerated target, declarations, function
    # and program against the archived bytes.  Reconstruct it once more here so
    # the test would fail if that comparison were weakened.
    from logos.kernel import ProgramRef
    from logos.portable import artifact_bytes, statement_declarations

    live = json.loads(artifact_bytes(
        theorem.name, theorem.statement, statement_declarations(theorem.statement),
        ProgramRef(theorem.program, theorem.statement),
    ))
    assert live["target"] == original["target"]
    assert live["functions"] == original["functions"]
    assert live["declarations"] == original["declarations"]
    assert {
        key: value for key, value in live["programs"][0].items() if key != "obligations"
    } == {
        key: value for key, value in original["programs"][0].items() if key != "obligations"
    }


def test_public_source_replays_every_obligation():
    receipt = verify_artifact(frozen_archive(), strict=True, source=adapt_function())
    payload = json.loads(receipt.artifact)
    obligations = {
        entry["name"]: entry["judgment"]
        for program in payload["programs"] for entry in program["obligations"]
    }
    assert set(obligations) == {
        "loop0.preserve", "loop0.exit", "loop0.variant_nonnegative",
        "loop0.variant_decreases", "main", "division0.nonzero",
        "division1.nonzero", "division2.nonzero",
    }
    for name, judgment in obligations.items():
        assert judgment["status"] == "verified", name
        assert judgment["assumptions"] == [], name
    assert obligations["loop0.exit"]["target"] == "loop0.exit"


def test_detached_archive_refuses_to_invent_the_source():
    with pytest.raises(LogosProofError, match="requires its explicit source function"):
        verify_artifact(frozen_archive(), strict=True)


def test_each_obligation_reports_its_own_first_missing_dependency(checker):
    executable, cwd = checker
    rows = _audit_adapt(adapt_function(), frozen_archive(), checker=executable, cwd=cwd)
    assert [name for name, _, _ in rows] == [
        "loop0.preserve", "loop0.exit", "loop0.variant_nonnegative",
        "loop0.variant_decreases", "main", "division0.nonzero",
        "division1.nonzero", "division2.nonzero",
    ]
    status = {name: (detail, digest) for name, detail, digest in rows}
    for verified in (
        "loop0.preserve", "loop0.exit", "loop0.variant_nonnegative",
        "loop0.variant_decreases", "main", "division0.nonzero",
        "division1.nonzero", "division2.nonzero",
    ):
        assert status[verified][0] == "verified", verified
        assert status[verified][1] is not None
    # The exit VC now fits the installed checker's global work budget because
    # the strict 0 < delta + 38 step is replaced by the total division sign law.
    assert status["loop0.exit"][0] == "verified"


def test_source_copy_with_the_same_bytes_is_accepted(tmp_path):
    source = Path("book/examples/punycode_adapt.py")
    copy = tmp_path / source.name
    copy.write_bytes(source.read_bytes())
    with _explicit_source(f"{copy}:adapt") as function:
        theorem, _, _ = _prepare(function, frozen_archive())
    assert theorem.name == "adapt_bias_nonnegative"


def test_changed_source_body_is_refused(tmp_path):
    source = Path("book/examples/punycode_adapt.py")
    changed = tmp_path / source.name
    changed.write_bytes(source.read_bytes().replace(b"delta > 455", b"delta > 456"))
    with _explicit_source(f"{changed}:adapt") as function:
        with pytest.raises(ValueError, match="source differs"):
            _prepare(function, frozen_archive())
        with pytest.raises(LogosProofError, match="source differs"):
            verify_artifact(frozen_archive(), strict=True, source=function)


def test_changed_archived_target_is_refused(monkeypatch):
    original = json.loads(frozen_archive())
    original["target"] = {"tag": "false"}
    mutated = json.dumps(original).encode()
    monkeypatch.setattr(program_adapt, "_ARCHIVE", sha256(mutated).hexdigest())
    with pytest.raises(ValueError, match="target differs"):
        _prepare(adapt_function(), mutated)


def test_changed_archived_premise_is_refused(monkeypatch):
    original = json.loads(frozen_archive())
    original["programs"][0]["requires"]["left"]["right"]["value"] = "1"
    mutated = json.dumps(original).encode()
    monkeypatch.setattr(program_adapt, "_ARCHIVE", sha256(mutated).hexdigest())
    with pytest.raises(ValueError, match="body or contract differs"):
        _prepare(adapt_function(), mutated)


def test_changed_archived_body_is_refused(monkeypatch):
    original = json.loads(frozen_archive())
    original["programs"][0]["body"][-1]["value"]["id"] = "p4"
    mutated = json.dumps(original).encode()
    monkeypatch.setattr(program_adapt, "_ARCHIVE", sha256(mutated).hexdigest())
    with pytest.raises(ValueError, match="body or contract differs"):
        _prepare(adapt_function(), mutated)


def test_missing_archived_obligation_is_refused(monkeypatch):
    original = json.loads(frozen_archive())
    original["programs"][0]["obligations"] = [
        item for item in original["programs"][0]["obligations"]
        if item["id"] != "loop0.variant_nonnegative"
    ]
    mutated = json.dumps(original).encode()
    monkeypatch.setattr(program_adapt, "_ARCHIVE", sha256(mutated).hexdigest())
    with pytest.raises(ValueError, match="obligations differ"):
        _prepare(adapt_function(), mutated)


def test_changed_archived_witness_fails_its_own_condition(monkeypatch, checker):
    executable, cwd = checker
    original = json.loads(frozen_archive())
    for item in original["programs"][0]["obligations"]:
        if item["id"] == "loop0.variant_nonnegative":
            item["proof"] = {"tag": "hyp_ref", "binder": "missing"}
    mutated = json.dumps(original).encode()
    monkeypatch.setattr(program_adapt, "_ARCHIVE", sha256(mutated).hexdigest())
    rows = _audit_adapt(adapt_function(), mutated, checker=executable, cwd=cwd)
    status = {name: detail for name, detail, _ in rows}
    assert status["loop0.variant_nonnegative"] != "verified"
    assert "missing" in status["loop0.variant_nonnegative"]


def test_unrelated_archive_is_refused():
    with pytest.raises(ValueError, match="archive differs"):
        _prepare(adapt_function(), frozen_archive() + b"\n")


def test_public_replay_returns_all_eight_obligations(checker):
    executable, cwd = checker
    receipt = _replay_adapt(adapt_function(), frozen_archive(), checker=executable, cwd=cwd)
    payload = json.loads(receipt.artifact)
    names = [entry["name"] for program in payload["programs"] for entry in program["obligations"]]
    assert names == [
        "loop0.preserve", "loop0.exit", "loop0.variant_nonnegative",
        "loop0.variant_decreases", "main", "division0.nonzero",
        "division1.nonzero", "division2.nonzero",
    ]


def _mutate_linear(node, mutate):
    """Mutate the first linear witness that carries terms and stop."""
    if isinstance(node, dict):
        if node.get("tag") == "linear" and node.get("terms"):
            mutate(node)
            return 1
        for value in node.values():
            if _mutate_linear(value, mutate):
                return 1
        return 0
    if isinstance(node, list):
        for value in node:
            if _mutate_linear(value, mutate):
                return 1
        return 0
    return 0


def _audit_mutated_preserve(monkeypatch, checker, mutate):
    executable, cwd = checker
    original = json.loads(frozen_archive())
    changed = 0
    for item in original["programs"][0]["obligations"]:
        if item["id"] == "loop0.preserve":
            changed = _mutate_linear(item["proof"], mutate)
    assert changed == 1
    mutated = json.dumps(original).encode()
    monkeypatch.setattr(program_adapt, "_ARCHIVE", sha256(mutated).hexdigest())
    rows = _audit_adapt(adapt_function(), mutated, checker=executable, cwd=cwd)
    return {name: detail for name, detail, _ in rows}


def test_negative_add_nonnegative_slack_is_refused(monkeypatch, checker):
    def mutate(proof):
        proof["conclusion"]["right"]["right"] = {"tag": "int", "value": "-36"}

    status = _audit_mutated_preserve(monkeypatch, checker, mutate)
    assert status["loop0.preserve"] != "verified"
    assert "linear combination" in status["loop0.preserve"]


def test_negative_add_nonnegative_coefficient_is_refused(monkeypatch, checker):
    def mutate(proof):
        proof["terms"][0]["coefficient"] = "-1"

    status = _audit_mutated_preserve(monkeypatch, checker, mutate)
    assert status["loop0.preserve"] != "verified"
    assert "negative linear coefficients" in status["loop0.preserve"]


def test_unrelated_binder_is_refused(monkeypatch, checker):
    def mutate(proof):
        proof["terms"][0]["binder"] = "a4"

    status = _audit_mutated_preserve(monkeypatch, checker, mutate)
    assert status["loop0.preserve"] != "verified"
    assert "linear combination" in status["loop0.preserve"]


def test_unmatched_operand_and_false_target_are_refused(monkeypatch, checker):
    def mutate(proof):
        proof["conclusion"]["right"]["right"] = {"tag": "bound", "index": 0}

    status = _audit_mutated_preserve(monkeypatch, checker, mutate)
    assert status["loop0.preserve"] != "verified"
    assert "linear combination" in status["loop0.preserve"]


def _audit_mutated_obligation(monkeypatch, checker, name, mutate):
    executable, cwd = checker
    original = json.loads(frozen_archive())
    changed = 0
    for item in original["programs"][0]["obligations"]:
        if item["id"] == name:
            changed = _mutate_linear(item["proof"], mutate)
    assert changed == 1
    mutated = json.dumps(original).encode()
    monkeypatch.setattr(program_adapt, "_ARCHIVE", sha256(mutated).hexdigest())
    rows = _audit_adapt(adapt_function(), mutated, checker=executable, cwd=cwd)
    return {name: detail for name, detail, _ in rows}


def test_positive_literal_law_requires_a_positive_offset(monkeypatch, checker):
    def mutate(proof):
        proof["conclusion"]["right"]["right"] = {"tag": "int", "value": "0"}

    status = _audit_mutated_obligation(monkeypatch, checker, "loop0.exit", mutate)
    assert status["loop0.exit"] != "verified"
    assert "linear combination" in status["loop0.exit"]


def test_positive_literal_law_requires_a_positive_literal(monkeypatch, checker):
    def mutate(proof):
        proof["conclusion"]["right"]["right"] = {"tag": "int", "value": "-38"}

    status = _audit_mutated_obligation(monkeypatch, checker, "loop0.exit", mutate)
    assert status["loop0.exit"] != "verified"
    assert "linear combination" in status["loop0.exit"]


def test_positive_literal_law_requires_a_unit_coefficient(monkeypatch, checker):
    def mutate(proof):
        proof["terms"][0]["coefficient"] = "-1"

    status = _audit_mutated_obligation(monkeypatch, checker, "loop0.exit", mutate)
    assert status["loop0.exit"] != "verified"
    assert "negative linear coefficients" in status["loop0.exit"]


def test_positive_literal_law_requires_the_cited_binder(monkeypatch, checker):
    def mutate(proof):
        proof["terms"][0]["binder"] = "a3"

    status = _audit_mutated_obligation(monkeypatch, checker, "loop0.exit", mutate)
    assert status["loop0.exit"] != "verified"
    assert "linear combination" in status["loop0.exit"]


def _mutated_division1_goal(mutate):
    import dataclasses
    from logos.expr import Eq, ForallNode, Implies, Not

    theorem, _, _ = _prepare(adapt_function(), frozen_archive())
    plan, = _source_obligations(theorem)

    def rebuild(node):
        if isinstance(node, ForallNode):
            return dataclasses.replace(node, body=rebuild(node.body))
        if isinstance(node, Implies):
            return dataclasses.replace(node, consequent=rebuild(node.consequent))
        if isinstance(node, Not):
            return dataclasses.replace(node, operand=rebuild(node.operand))
        if isinstance(node, Eq):
            return mutate(node)
        return node

    return rebuild(plan.conditions["division1.nonzero"]), plan.source_ref, {}


def test_division1_wrong_equality_is_refused():
    import dataclasses
    goal, source_ref, archived = _mutated_division1_goal(
        lambda eq: dataclasses.replace(eq, right=type(eq.right)(1)),
    )
    with pytest.raises(Exception, match="integer order premises"):
        _elaborate("division1.nonzero", goal, source_ref, archived)


def test_division1_zero_offset_is_refused():
    import dataclasses
    from logos.expr import Add, Lit

    def mutate(eq):
        left = eq.left
        assert isinstance(left, Add)
        return dataclasses.replace(eq, left=dataclasses.replace(left, right=Lit(0)))

    goal, source_ref, archived = _mutated_division1_goal(mutate)
    with pytest.raises(Exception):
        _elaborate("division1.nonzero", goal, source_ref, archived)


def _find_div_lt_application(node):
    if isinstance(node, dict):
        if node.get("tag") == "implies_elim":
            inner = node.get("implication", {})
            if inner.get("tag") == "implies_elim" and inner.get("implication", {}).get("id") == "div_lt":
                return node
        for value in node.values():
            found = _find_div_lt_application(value)
            if found is not None:
                return found
    elif isinstance(node, list):
        for value in node:
            found = _find_div_lt_application(value)
            if found is not None:
                return found
    return None


def _audit_mutated_variant(monkeypatch, checker, mutate):
    executable, cwd = checker
    original = json.loads(frozen_archive())
    for item in original["programs"][0]["obligations"]:
        if item["id"] == "loop0.variant_decreases":
            mutate(item["proof"])
    mutated = json.dumps(original).encode()
    monkeypatch.setattr(program_adapt, "_ARCHIVE", sha256(mutated).hexdigest())
    rows = _audit_adapt(adapt_function(), mutated, checker=executable, cwd=cwd)
    return {name: detail for name, detail, _ in rows}


def test_variant_decreases_requires_the_div_lt_guard(monkeypatch, checker):
    def mutate(proof):
        node = _find_div_lt_application(proof)
        assert node is not None
        applied = node["implication"]
        node.clear()
        node.update(applied)

    status = _audit_mutated_variant(monkeypatch, checker, mutate)
    assert status["loop0.variant_decreases"] != "verified"
    assert "type mismatch" in status["loop0.variant_decreases"]


def test_variant_decreases_requires_the_div_lt_witness(monkeypatch, checker):
    def mutate(proof):
        node = _find_div_lt_application(proof)
        assert node is not None
        node["implication"]["premise"]["terms"][0]["binder"] = "a3"

    status = _audit_mutated_variant(monkeypatch, checker, mutate)
    assert status["loop0.variant_decreases"] != "verified"
    assert "linear combination" in status["loop0.variant_decreases"]


def test_variant_decreases_refuses_a_different_divisor(monkeypatch, checker):
    def mutate(proof):
        node = _find_div_lt_application(proof)
        assert node is not None
        node["implication"]["implication"]["args"][1]["value"] = "1"

    status = _audit_mutated_variant(monkeypatch, checker, mutate)
    assert status["loop0.variant_decreases"] != "verified"
    assert "div_lt" in status["loop0.variant_decreases"]


def test_variant_decreases_refuses_a_wrong_guard_literal(monkeypatch, checker):
    def mutate(proof):
        node = _find_div_lt_application(proof)
        assert node is not None
        node["premise"]["conclusion"]["right"]["value"] = "1"

    status = _audit_mutated_variant(monkeypatch, checker, mutate)
    assert status["loop0.variant_decreases"] != "verified"
    assert "type mismatch" in status["loop0.variant_decreases"]


def test_strict_premise_is_checked_as_its_own_certificate(checker):
    executable, cwd = checker
    theorem, archived, _ = _prepare(adapt_function(), frozen_archive())
    evidence = _strict_premise_evidence(theorem, archived)
    assert evidence.target == "loop0.exit.strict_premise"
    checked = _check_strict_premise(theorem, archived, checker=executable, cwd=cwd)
    judgment = json.loads(checked.judgment_json)
    assert judgment["status"] == "verified"
    assert judgment["assumptions"] == []
    assert judgment["type"] == evidence.expected_type
    # The replaced step is still validated through its original strict provider.
    assert b"positiveAddScaled_4_6" in evidence.artifact
    assert b"addPositiveLiteral_38" in evidence.artifact
    assert b"div_nonneg_total" not in evidence.artifact


def test_exit_artifact_omits_the_strict_positive_provider():
    theorem, archived, _ = _prepare(adapt_function(), frozen_archive())
    plan, = _source_obligations(theorem)
    evidence = _elaborate(
        "loop0.exit", plan.conditions["loop0.exit"], plan.source_ref, archived,
    )
    identifiers = {entry["id"] for entry in json.loads(evidence.artifact)["declarations"]}
    assert "div_nonneg_total" in identifiers
    assert "positiveAddScaled_4_6" not in identifiers
    assert "addPositiveLiteral_38" not in identifiers
    assert "div_nonneg" not in identifiers


def _find_total_div_application(node):
    if isinstance(node, dict):
        if node.get("tag") == "implies_elim":
            inner = node.get("implication", {})
            if inner.get("tag") == "implies_elim":
                law = inner.get("implication", {})
                if law.get("tag") == "core_law" and law.get("id") == "div_nonneg":
                    return node
        for value in node.values():
            found = _find_total_div_application(value)
            if found is not None:
                return found
    elif isinstance(node, list):
        for value in node:
            found = _find_total_div_application(value)
            if found is not None:
                return found
    return None


def _audit_mutated_exit(monkeypatch, checker, mutate):
    executable, cwd = checker
    original = json.loads(frozen_archive())
    for item in original["programs"][0]["obligations"]:
        if item["id"] == "loop0.exit":
            node = _find_total_div_application(item["proof"])
            assert node is not None
            mutate(node)
    mutated = json.dumps(original).encode()
    monkeypatch.setattr(program_adapt, "_ARCHIVE", sha256(mutated).hexdigest())
    rows = _audit_adapt(adapt_function(), mutated, checker=executable, cwd=cwd)
    return {name: detail for name, detail, _ in rows}


def test_exit_refuses_a_swapped_division_argument(monkeypatch, checker):
    def mutate(node):
        arguments = node["implication"]["implication"]["args"]
        arguments[0], arguments[1] = arguments[1], arguments[0]

    status = _audit_mutated_exit(monkeypatch, checker, mutate)
    assert status["loop0.exit"] != "verified"


def test_exit_refuses_a_changed_law_denominator_offset(monkeypatch, checker):
    def mutate(node):
        node["implication"]["implication"]["args"][1]["right"]["value"] = "37"

    status = _audit_mutated_exit(monkeypatch, checker, mutate)
    assert status["loop0.exit"] != "verified"


def test_exit_refuses_a_replaced_strict_premise(monkeypatch, checker):
    def mutate(node):
        node["premise"] = {"tag": "hyp_ref", "binder": "a4"}

    status = _audit_mutated_exit(monkeypatch, checker, mutate)
    assert status["loop0.exit"] != "verified"


def test_source_with_division_by_zero_is_refused(tmp_path):
    source = Path("book/examples/punycode_adapt.py")
    changed = tmp_path / source.name
    changed.write_bytes(source.read_bytes().replace(
        b"delta += delta // numchars", b"delta += delta // 0",
    ))
    with _explicit_source(f"{changed}:adapt") as function:
        with pytest.raises(ValueError, match="source differs"):
            _prepare(function, frozen_archive())


def test_extra_archived_obligation_is_refused(monkeypatch):
    original = json.loads(frozen_archive())
    original["programs"][0]["obligations"].append(
        {"id": "loop0.extra", "proof": {"tag": "hyp_ref", "binder": "missing"}},
    )
    mutated = json.dumps(original).encode()
    monkeypatch.setattr(program_adapt, "_ARCHIVE", sha256(mutated).hexdigest())
    with pytest.raises(ValueError, match="obligations differ"):
        _prepare(adapt_function(), mutated)


def test_swapped_archived_conditions_are_refused(monkeypatch):
    original = json.loads(frozen_archive())
    requires = original["programs"][0]["requires"]
    requires["left"], requires["right"] = requires["right"], requires["left"]
    mutated = json.dumps(original).encode()
    monkeypatch.setattr(program_adapt, "_ARCHIVE", sha256(mutated).hexdigest())
    with pytest.raises(ValueError, match="differs"):
        _prepare(adapt_function(), mutated)


def test_strict_premise_certificate_refuses_a_mutated_step(monkeypatch, checker):
    executable, cwd = checker
    original = json.loads(frozen_archive())
    for item in original["programs"][0]["obligations"]:
        if item["id"] == "loop0.exit":
            node = _find_total_div_application(item["proof"])
            node["premise"]["terms"][0]["coefficient"] = "2"
    mutated = json.dumps(original).encode()
    monkeypatch.setattr(program_adapt, "_ARCHIVE", sha256(mutated).hexdigest())
    theorem, archived, _ = _prepare(adapt_function(), mutated)
    with pytest.raises(Exception):
        _check_strict_premise(theorem, archived, checker=executable, cwd=cwd)
