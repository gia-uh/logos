"""The diagonal le_total instance is translated through le_refl, not assumed."""
from __future__ import annotations

import json
import shutil

import pytest

import logos
from logos.foundation_v2.legacy_math import _legacy_translator, require
from logos.foundation_v2.translate import _globals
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


def declarations():
    return [
        *({"id": name, "name": name, "sort": "int"} for name in ("a", "b", "c")),
        {"id": "s", "name": "s", "sort": "seq"},
    ]


def spine(term):
    arguments = []
    while term["tag"] == "app":
        arguments.append(term["argument"])
        term = term["function"]
    return term, tuple(reversed(arguments))


def test_diagonal_le_total_elaborates_through_le_refl():
    a = node("symbol", id="a")
    law = node("core_law", id="le_total", args=[a, a])
    proof = node("or_elim", proof=law, binder="same",
                 left=node("hyp_ref", binder="same"),
                 right=node("hyp_ref", binder="same"))
    target = node("le", left=a, right=a)
    receipt = verify_artifact(bundle(target, proof, declarations=declarations()), strict=True)
    artifact = receipt.artifact

    assert b'"le_refl"' in artifact
    assert b'"logic.Or.0.0.left"' in artifact
    assert b'"le_total"' not in artifact
    assert b'"postulate"' not in artifact

    data = json.loads(artifact)
    declaration = next(item for item in data["declarations"] if item["id"] == data["target"])
    codomain = declaration["type"]
    while codomain["tag"] == "pi":
        codomain = codomain["body"]
    head, arguments = spine(codomain)
    assert head == {"tag": "global", "id": "Int.le"}
    assert arguments[0] == arguments[1]


def test_distinct_le_total_operands_do_not_get_the_diagonal_proof():
    a = node("symbol", id="a")
    b = node("symbol", id="b")
    target = node("or", left=node("le", left=a, right=b),
                  right=node("le", left=b, right=a))
    proof = node("core_law", id="le_total", args=[a, b])
    with pytest.raises(LogosProofError, match="no checked native declaration for 'le_total'"):
        import_artifact(bundle(target, proof, declarations=declarations()))


def test_le_refl_provider_closure_does_not_reference_le_total_or_a_legacy_row():
    translator = _legacy_translator()
    require(translator, "le_refl")
    assert "le_refl" in translator.declarations
    assert translator.declarations["le_refl"]["kind"] == "theorem"

    ids = set(translator.declarations)
    referenced = _globals(list(translator.declarations.values()))
    for names in (ids, referenced):
        assert not any("le_total" in name for name in names)
        assert not any(name.startswith("legacy.") for name in names)
