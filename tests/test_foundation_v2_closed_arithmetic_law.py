"""Closed core-law arithmetic is proved by checked computation, not a provider."""
from __future__ import annotations

import json
import shutil

import pytest

import logos
from logos.portable import LogosProofError, import_artifact, verify_artifact


@pytest.fixture(autouse=True)
def require_foundation_checker():
    if shutil.which("logos") is None:
        pytest.skip("install the native logos checker")


def node(tag, **fields):
    return {"tag": tag, **fields}


def bundle(target, proof, **fields):
    return json.dumps({
        "format": logos.portable.FORMAT, "theory": logos.portable.THEORY,
        "declarations": [], "custom_axioms": [], "lemmas": [],
        "target": target, "proof": proof, **fields,
    }).encode()


def sub(left, right):
    return node("sub", left=node("int", value=str(left)), right=node("int", value=str(right)))


def add_inverse(value):
    return node("core_law", id="add_inverse", args=[node("int", value=str(value))])


def closed_transport(left, right):
    """The exact block used by the frozen cold/warm rows for one equality."""
    return node("block", steps=[
        add_inverse(left),
        add_inverse(right),
        node("symm", proof=node("step_ref", index=1)),
        node("trans", left=node("step_ref", index=0),
             right=node("step_ref", index=2)),
    ], result=3)


def test_closed_add_inverse_keeps_the_legacy_subtraction_target():
    target = node("eq", left=sub(2, 2), right=sub(4, 4))
    receipt = verify_artifact(bundle(target, closed_transport(2, 4)), strict=True)
    artifact = receipt.artifact

    # The native target is the translated legacy law statement, not a
    # replacement computed from the target alone.
    assert b'"Int.sub"' in artifact
    assert b'"postulate"' not in artifact


def test_closed_add_inverse_accepts_zero_and_one_literals():
    for value in (0, 1, 2, 4):
        target = node("eq", left=sub(value, value), right=sub(value, value))
        verify_artifact(bundle(target, closed_transport(value, value)), strict=True)


def test_unknown_core_law_fails_closed():
    target = node("eq", left=node("int", value="0"), right=node("int", value="0"))
    proof = node("core_law", id="invented_law", args=[])
    with pytest.raises(LogosProofError, match="unsupported legacy evidence core_law/invented_law"):
        import_artifact(bundle(target, proof))


@pytest.mark.parametrize("args, message", [
    ([], "wrong argument count for legacy law 'add_inverse'"),
    ([node("int", value="2"), node("int", value="3")],
     "wrong argument count for legacy law 'add_inverse'"),
    ([node("false")], "core law 'add_inverse' expects an int argument"),
])
def test_closed_core_law_rejects_malformed_arguments(args, message):
    target = node("eq", left=node("int", value="0"), right=node("int", value="0"))
    proof = node("core_law", id="add_inverse", args=args)
    with pytest.raises(LogosProofError, match=message):
        import_artifact(bundle(target, proof))


def test_symbolic_add_inverse_still_requires_a_universal_proof():
    variable = node("bound", index=0)
    body = node("eq",
                left=node("add", left=variable, right=node("neg", operand=variable)),
                right=node("int", value="0"))
    target = node("forall", name="a", sort="int", body=body)
    proof = node("forall_intro", name="a", sort="int",
                 body=node("core_law", id="add_inverse", args=[variable]))
    with pytest.raises(LogosProofError, match="no checked native declaration for 'add_inverse'"):
        import_artifact(bundle(target, proof))


def test_same_target_with_a_bad_proof_fails():
    target = node("eq", left=sub(2, 2), right=sub(4, 4))
    proof = node("refl", term=node("int", value="1"))
    with pytest.raises(LogosProofError, match="type mismatch"):
        verify_artifact(bundle(target, proof), strict=True)


def test_mutated_non_equal_conclusion_fails():
    target = node("eq", left=sub(2, 2), right=node("int", value="0"))
    verify_artifact(bundle(target, add_inverse(2)), strict=True)

    target["right"] = node("int", value="1")
    with pytest.raises(LogosProofError, match="type mismatch"):
        verify_artifact(bundle(target, add_inverse(2)), strict=True)
