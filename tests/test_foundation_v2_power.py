"""Public-wheel checks for the legacy power migration.

These tests import only the published ``logos.portable`` surface, so the
installed wheel exercises the same path as the repository checkout.
"""
import json

import pytest

from logos.portable import LogosProofError, import_artifact, verify_artifact


def node(tag, **fields):
    return {"tag": tag, **fields}


def bundle(target, proof, **fields):
    return json.dumps({
        "format": "logos-proof-v1", "theory": "logos-core-v1",
        "declarations": [], "custom_axioms": [], "lemmas": [],
        "target": target, "proof": proof, **fields,
    }).encode()


def application(term):
    arguments = []
    while term["tag"] == "app":
        arguments.append(term["argument"])
        term = term["function"]
    return term, list(reversed(arguments))


def target_sides(artifact):
    document = json.loads(artifact)
    theorem = next(item for item in document["declarations"]
                   if item["id"] == document["target"])
    head, arguments = application(theorem["type"])
    assert head == {"tag": "global", "id": "logic.Eq.0"}
    assert len(arguments) == 3
    return arguments[1], arguments[2]


def product_leaves(term):
    head, arguments = application(term)
    if head == {"tag": "global", "id": "Int.mul"} and len(arguments) == 2:
        return product_leaves(arguments[0]) + product_leaves(arguments[1])
    return 1


def product_depth(term):
    head, arguments = application(term)
    if head == {"tag": "global", "id": "Int.mul"} and len(arguments) == 2:
        return 1 + max(product_depth(arguments[0]), product_depth(arguments[1]))
    return 0


def contains_global(term, identifier):
    if isinstance(term, dict):
        if term.get("tag") == "global" and term["id"] == identifier:
            return True
        return any(contains_global(value, identifier) for value in term.values())
    if isinstance(term, list):
        return any(contains_global(value, identifier) for value in term)
    return False


def closed_power(artifact):
    document = json.loads(artifact)
    theorem = next(item for item in document["declarations"]
                   if item["id"] == document["target"])
    head, arguments = application(theorem["type"])
    assert head == {"tag": "global", "id": "logic.Eq.0"}
    return arguments[1], arguments[2]


def test_closed_power_keeps_the_base_and_rejects_a_wrong_numeral():
    base = node("add", left=node("int", value="1"), right=node("int", value="1"))
    power = node("pow", base=base, exponent=4)
    claim = node("eq", left=power, right=node("int", value="16"))
    artifact = import_artifact(bundle(claim, node("refl", term=power)))

    left, right = closed_power(artifact)
    assert contains_global(left, "Int.mul")
    assert contains_global(left, "Int.add")
    assert product_leaves(left) >= 4
    assert right != left
    verify_artifact(artifact, strict=True)

    poisoned = import_artifact(bundle(
        node("eq", left=power, right=node("int", value="15")),
        node("refl", term=power),
    ))
    with pytest.raises(LogosProofError, match="type mismatch"):
        verify_artifact(poisoned, strict=True)

    wrong_evidence = import_artifact(bundle(claim, node("refl", term=node("int", value="15"))))
    with pytest.raises(LogosProofError, match="type mismatch"):
        verify_artifact(wrong_evidence, strict=True)


def test_closed_256_power_is_a_base_product_not_a_literal():
    base = node("add", left=node("int", value="1"), right=node("int", value="1"))
    power = node("pow", base=base, exponent=256)
    claim = node("eq", left=power, right=node("int", value=str(2**256)))
    artifact = import_artifact(bundle(claim, node("refl", term=power)))

    left, right = closed_power(artifact)
    assert contains_global(left, "Int.mul")
    assert contains_global(left, "Int.add")
    assert product_leaves(left) == 256
    assert product_depth(left) <= 16
    assert right != left

    # The native checker cannot finish this product under its current work
    # budget.  Record that as pending instead of accepting a literal-only
    # target, and show that the wrong numeral is not verified either.
    with pytest.raises(LogosProofError, match="work limit exceeded"):
        verify_artifact(artifact, strict=True)
    wrong = import_artifact(bundle(
        node("eq", left=power, right=node("int", value=str(2**256 - 1))),
        node("refl", term=power),
    ))
    with pytest.raises(LogosProofError, match="work limit exceeded"):
        verify_artifact(wrong, strict=True)


@pytest.mark.parametrize("exponent", [-1, 2**32])
def test_power_rejects_out_of_domain_exponents(exponent):
    base = node("int", value="2")
    power = node("pow", base=base, exponent=exponent)
    with pytest.raises(LogosProofError, match="invalid unsigned legacy integer"):
        import_artifact(bundle(node("eq", left=power, right=power),
                               node("refl", term=power)))


def test_power_rejects_open_exponent_over_the_conversion_budget():
    x = node("symbol", id="x")
    power = node("pow", base=x, exponent=161)
    declarations = [{"id": "x", "name": "x", "sort": "int"}]
    with pytest.raises(LogosProofError, match="power conversion exceeds resource limit"):
        import_artifact(bundle(node("eq", left=power, right=power),
                               node("refl", term=power), declarations=declarations))


def test_power_rejects_a_closed_result_over_the_integer_budget():
    power = node("pow", base=node("int", value="2"), exponent=65_536)
    with pytest.raises(LogosProofError, match="integer conversion exceeds resource limit"):
        import_artifact(bundle(node("eq", left=power, right=power),
                               node("refl", term=power)))


def test_power_rejects_a_non_integer_base():
    power = node("pow", base=node("false"), exponent=2)
    with pytest.raises(LogosProofError, match="pow expects int"):
        import_artifact(bundle(node("eq", left=power, right=power),
                               node("refl", term=power)))
