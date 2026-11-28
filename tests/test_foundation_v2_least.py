"""Checks for the least-element adapter from legacy v1 evidence.

The adapter is exercised only where the checked arithmetic foundation is
available, plus pure unit tests for its syntactic helpers that run anywhere.
"""

import hashlib
import json
import shutil
import subprocess
import sys

import pytest

from logos.foundation_v2.legacy_least import (
    _predicate_at,
    _replace,
    _shift,
    least_handler,
)
from logos.portable import LogosProofError, import_artifact, verify_artifact


def B(index):
    return {"tag": "bound", "index": index}


def int_literal(value):
    return {"tag": "int", "value": str(value)}


def lt(left, right):
    return {"tag": "lt", "left": left, "right": right}


def eq(left, right):
    return {"tag": "eq", "left": left, "right": right}


def conjunction(left, right):
    return {"tag": "and", "left": left, "right": right}


def negation(operand):
    return {"tag": "not", "operand": operand}


def implication(left, right):
    return {"tag": "implies", "left": left, "right": right}


def exists(name, body):
    return {"tag": "exists", "name": name, "sort": "int", "body": body}


def bundle(target, proof, *, declarations=(), functions=(), custom_axioms=()):
    return json.dumps({
        "format": "logos-proof-v1", "theory": "logos-core-v1",
        "declarations": list(declarations), "custom_axioms": list(custom_axioms),
        "lemmas": [], "functions": list(functions),
        "target": target, "proof": proof,
    }).encode()


def least_conclusion(predicate, bound, name="m"):
    """The exact v1 conclusion of ``least`` for the given predicate."""
    witness = B(0)
    minimum = B(0)
    outer = B(1)
    return exists(name, conjunction(
        conjunction(
            negation(lt(witness, bound)),
            predicate,
        ),
        {"tag": "forall", "name": "minimum", "sort": "int", "body": implication(
            conjunction(
                negation(lt(minimum, bound)),
                lt(minimum, outer),
            ),
            negation(predicate),
        )},
    ))


def at_bound_bundle():
    """A real v1 proof whose least witness is exactly the lower bound."""
    zero = int_literal(0)
    predicate = eq(B(0), zero)
    goal = least_conclusion(predicate, zero)
    nonempty_goal = exists("m", conjunction(negation(lt(B(0), zero)), predicate))
    nonempty = {
        "tag": "exists_intro", "goal": nonempty_goal, "witness": zero,
        "proof": {"tag": "and_intro",
                  "left": {"tag": "not_intro", "proof": {
                      "tag": "implies_intro", "binder": "back",
                      "premise": lt(zero, zero),
                      "body": {"tag": "not_elim",
                               "negation": {"tag": "core_law", "id": "lt_irrefl",
                                            "args": [zero]},
                               "premise": {"tag": "hyp_ref", "binder": "back"}}}},
                  "right": {"tag": "refl", "term": zero}},
    }
    proof = {"tag": "least", "bound": zero, "name": "m",
             "predicate": predicate, "nonempty": nonempty}
    return bundle(goal, proof)


def postulate_bundle():
    """A least whose witness proof reaches a declared custom axiom."""
    zero = int_literal(0)
    predicate = eq(B(0), zero)
    goal = least_conclusion(predicate, zero)
    nonempty_goal = exists("m", conjunction(negation(lt(B(0), zero)), predicate))
    nonempty = {
        "tag": "exists_intro", "goal": nonempty_goal, "witness": zero,
        "proof": {"tag": "and_intro",
                  "left": {"tag": "not_intro", "proof": {
                      "tag": "implies_intro", "binder": "back",
                      "premise": lt(zero, zero),
                      "body": {"tag": "not_elim",
                               "negation": {"tag": "core_law", "id": "lt_irrefl",
                                            "args": [zero]},
                               "premise": {"tag": "hyp_ref", "binder": "back"}}}},
                  "right": {"tag": "axiom_ref", "id": "p_zero"}},
    }
    proof = {"tag": "least", "bound": zero, "name": "m",
             "predicate": predicate, "nonempty": nonempty}
    return bundle(goal, proof, custom_axioms=[
        {"id": "p_zero", "statement": eq(zero, zero)},
    ])


def malformed_witness_bundle():
    """A least whose nonempty conclusion is not an existential introduction."""
    zero = int_literal(0)
    predicate = eq(B(0), zero)
    goal = least_conclusion(predicate, zero)
    nonempty_goal = exists("m", conjunction(negation(lt(B(0), zero)), predicate))
    least = {"tag": "least", "bound": zero, "name": "m", "predicate": predicate,
             "nonempty": {"tag": "note", "text": "not a witness",
                          "body": {"tag": "hyp_ref", "binder": "nonempty"}}}
    proof = {"tag": "implies_intro", "binder": "nonempty",
             "premise": nonempty_goal, "body": least}
    return bundle(implication(nonempty_goal, goal), proof)


def different_witness_bundle():
    """A valid least whose witness is a symbol, not the lower bound."""
    zero = int_literal(0)
    symbol = {"tag": "symbol", "id": "w"}
    predicate = eq(B(0), B(0))
    premise = conjunction(negation(lt(symbol, zero)), eq(symbol, symbol))
    nonempty = {
        "tag": "exists_intro",
        "goal": exists("m", conjunction(negation(lt(B(0), zero)), predicate)),
        "witness": symbol,
        "proof": {"tag": "hyp_ref", "binder": "witness"},
    }
    least = {"tag": "least", "bound": zero, "name": "m",
             "predicate": predicate, "nonempty": nonempty}
    target = implication(premise, least_conclusion(predicate, zero))
    proof = {"tag": "implies_intro", "binder": "witness", "premise": premise,
             "body": least}
    return bundle(target, proof, declarations=[{"id": "w", "name": "w", "sort": "int"}])


def mismatched_bundle():
    """The least predicate does not match the nonempty evidence."""
    zero = int_literal(0)
    symbol = {"tag": "symbol", "id": "w"}
    evidence_predicate = eq(B(0), B(0))
    least_predicate = eq(B(0), int_literal(1))
    premise = conjunction(negation(lt(symbol, zero)), eq(symbol, symbol))
    nonempty = {
        "tag": "exists_intro",
        "goal": exists("m", conjunction(negation(lt(B(0), zero)), evidence_predicate)),
        "witness": symbol,
        "proof": {"tag": "hyp_ref", "binder": "witness"},
    }
    least = {"tag": "least", "bound": zero, "name": "m",
             "predicate": least_predicate, "nonempty": nonempty}
    target = implication(premise, least_conclusion(least_predicate, zero))
    proof = {"tag": "implies_intro", "binder": "witness", "premise": premise,
             "body": least}
    return bundle(target, proof, declarations=[{"id": "w", "name": "w", "sort": "int"}])


def requires_foundation():
    if shutil.which("logos") is None:
        pytest.skip("install the native logos checker")
    pytest.importorskip("logos.foundation_v2.arithmetic")


def translate(raw, *, abstract=("Int.lt",)):
    translator = pytest.importorskip("logos.foundation_v2.legacy_math")._legacy_translator(
        proof_handlers={"least": least_handler}, abstract_globals=abstract,
    )
    return import_artifact(raw, translator=translator), translator


def installed(tmp_path, *arguments, stdin=b""):
    completed = subprocess.run(
        [sys.executable, "-I", "-m", "logos", *arguments],
        input=stdin, capture_output=True, cwd=tmp_path,
    )
    if completed.returncode == 1 and b"No module named logos" in completed.stderr:
        pytest.skip("install the wheel to exercise the public author/check route")
    return completed


def expected_target(raw):
    submitted = json.loads(translate(raw)[0])
    declarations = {entry["id"]: entry for entry in submitted["declarations"]}
    return submitted["target"], declarations[submitted["target"]]["type"]


def test_syntactic_helpers_respect_binders():
    predicate = conjunction(lt(B(0), B(1)), exists("q", eq(B(2), B(0))))
    assert _shift(predicate, 1) == conjunction(lt(B(1), B(2)), exists("q", eq(B(3), B(0))))
    shifted = _shift(predicate, 2)
    assert _replace(shifted, 2, int_literal(7)) == conjunction(
        lt(int_literal(7), B(3)), exists("q", eq(B(4), B(0))))
    assert _predicate_at(predicate, 1, B(0)) == conjunction(
        lt(B(0), B(2)), exists("q", eq(B(3), B(0))))


def test_least_at_the_lower_bound_checks_strictly():
    requires_foundation()
    artifact, translator = translate(at_bound_bundle())
    assert any(entry["id"] == "lt_irrefl" for entry in translator.declarations.values())
    verify_artifact(artifact, strict=True)
    submitted = json.loads(artifact)
    assert submitted["format"] == "logos-proof-v2"
    assert submitted["foundation"] == "logos-foundation-v1"
    assert all(entry["kind"] != "postulate" for entry in submitted["declarations"])
    from logos.portable import inspect_artifact
    assert "## Reachable postulates\n\nNone." in inspect_artifact(artifact, strict=True)


def test_least_at_the_lower_bound_keeps_the_witness_proof():
    requires_foundation()
    artifact, _ = translate(at_bound_bundle(), abstract=())
    submitted = json.loads(artifact)
    target = submitted["declarations"][-1]
    text = json.dumps(target["body"])
    assert "logic.And.0.0.elim.0" in text
    assert "lt_irrefl" in text


def test_least_with_a_different_witness_is_refused():
    requires_foundation()
    with pytest.raises(LogosProofError, match="no checked native least provider"):
        translate(different_witness_bundle())


def test_least_with_mismatched_nonempty_evidence_is_refused():
    requires_foundation()
    with pytest.raises(LogosProofError, match="least element requires a nonempty witness"):
        translate(mismatched_bundle())


def test_least_requires_the_nonempty_field():
    requires_foundation()
    zero = int_literal(0)
    predicate = eq(B(0), zero)
    raw = bundle(least_conclusion(predicate, zero),
                 {"tag": "least", "bound": zero, "name": "m", "predicate": predicate})
    with pytest.raises(LogosProofError):
        translate(raw)


def test_least_predicate_must_stay_in_scope():
    requires_foundation()
    zero = int_literal(0)
    predicate = eq(B(5), zero)
    nonempty = {
        "tag": "exists_intro",
        "goal": exists("m", conjunction(negation(lt(B(0), zero)), predicate)),
        "witness": zero,
        "proof": {"tag": "and_intro",
                  "left": {"tag": "hyp_ref", "binder": "missing"},
                  "right": {"tag": "refl", "term": zero}},
    }
    raw = bundle(least_conclusion(predicate, zero), {
        "tag": "least", "bound": zero, "name": "m",
        "predicate": predicate, "nonempty": nonempty,
    })
    with pytest.raises(LogosProofError):
        translate(raw)


def test_default_translator_registers_least_and_keeps_overrides():
    legacy_math = pytest.importorskip("logos.foundation_v2.legacy_math")
    assert legacy_math._legacy_translator().proof_handlers["least"] is least_handler
    sentinel = lambda *_: None
    overridden = legacy_math._legacy_translator(proof_handlers={"least": sentinel})
    assert overridden.proof_handlers["least"] is sentinel


def test_installed_public_author_and_check_at_the_lower_bound(tmp_path):
    requires_foundation()
    raw = at_bound_bundle()
    source = hashlib.sha256(raw).hexdigest()
    target, target_type = expected_target(raw)

    output = tmp_path / "least.v2.logos"
    authored = installed(tmp_path, "author", "-", str(output), stdin=raw)
    assert authored.returncode == 0, authored.stderr.decode()
    submitted = json.loads(output.read_bytes())
    declarations = {entry["id"]: entry for entry in submitted["declarations"]}
    assert hashlib.sha256(raw).hexdigest() == source
    assert submitted["format"] == "logos-proof-v2"
    assert submitted["target"] == target
    assert declarations[target]["type"] == target_type
    assert declarations[target]["kind"] == "theorem"
    assert all(entry["kind"] != "postulate" for entry in submitted["declarations"])

    checked = installed(tmp_path, "check", str(output))
    assert checked.returncode == 0, checked.stderr.decode()
    assert checked.stdout.startswith(b"verified ")
    strict = installed(tmp_path, "check", "--strict", str(output))
    assert strict.returncode == 0, strict.stderr.decode()
    assert strict.stdout.startswith(b"verified ")
    strict_author = tmp_path / "strict.v2.logos"
    authored_strict = installed(tmp_path, "author", "--strict", "-", str(strict_author),
                                stdin=raw)
    assert authored_strict.returncode == 0, authored_strict.stderr.decode()
    assert strict_author.read_bytes() == output.read_bytes()


def test_installed_public_route_keeps_a_reachable_postulate(tmp_path):
    requires_foundation()
    raw = postulate_bundle()
    source = hashlib.sha256(raw).hexdigest()
    target, target_type = expected_target(raw)

    output = tmp_path / "postulate.v2.logos"
    authored = installed(tmp_path, "author", "-", str(output), stdin=raw)
    assert authored.returncode == 0, authored.stderr.decode()
    submitted = json.loads(output.read_bytes())
    declarations = {entry["id"]: entry for entry in submitted["declarations"]}
    assert hashlib.sha256(raw).hexdigest() == source
    assert submitted["target"] == target
    assert declarations[target]["type"] == target_type
    assert declarations["p_zero"]["kind"] == "postulate"
    assert declarations["p_zero"]["origin"] == "declared v1 custom axiom: p_zero"

    checked = installed(tmp_path, "check", str(output))
    assert checked.returncode == 0, checked.stderr.decode()
    inspected = installed(tmp_path, "inspect", str(output))
    assert inspected.returncode == 0, inspected.stderr.decode()
    assert b"declared v1 custom axiom: p_zero" in inspected.stdout
    strict = installed(tmp_path, "check", "--strict", str(output))
    assert strict.returncode == 3, strict.stderr.decode()
    strict_author = tmp_path / "postulate-strict.v2.logos"
    authored_strict = installed(tmp_path, "author", "--strict", "-", str(strict_author),
                                stdin=raw)
    assert authored_strict.returncode == 3, authored_strict.stderr.decode()
    assert not strict_author.exists()


def test_installed_public_author_refuses_a_malformed_witness(tmp_path):
    requires_foundation()
    output = tmp_path / "malformed.v2.logos"
    authored = installed(tmp_path, "author", "-", str(output), stdin=malformed_witness_bundle())
    assert authored.returncode == 1
    assert b"no checked native least provider for this witness" in authored.stderr
    assert not output.exists()


def test_installed_public_author_refuses_a_different_witness(tmp_path):
    requires_foundation()
    output = tmp_path / "different.v2.logos"
    authored = installed(tmp_path, "author", "-", str(output),
                         stdin=different_witness_bundle())
    assert authored.returncode == 1
    assert b"no checked native least provider for this witness" in authored.stderr
    assert not output.exists()
