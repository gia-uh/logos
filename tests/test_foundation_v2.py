import json
from pathlib import Path
import shutil

import pytest

import logos
from logos.foundation_v2 import wire
from logos.portable import LogosProofError, import_artifact, verify_artifact
from logos.tactics import assumption, intro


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


def test_authoring_selection_checks_and_exports_v2(tmp_path):
    proposition = logos.var("P", bool)
    proof = logos.prove(proposition >> proposition, [intro("hyp"), assumption()])
    assert logos.check(proof, strict=True) is proof
    receipt = logos.export_proof(proof, tmp_path / "proof.logos")
    assert json.loads(receipt.artifact)["format"] == wire.FORMAT
    assert "## Reachable postulates\n\nNone." in proof.inspect()
    proof.declarations = ()
    assert proof.receipt is None


def test_quantifier_instantiation_ignores_proof_binders_in_legacy_scope():
    p = node("bound", index=0)
    q = node("bound", index=1)
    quantified = node("forall", name="X", sort="prop",
                      body=node("implies", left=p, right=p))
    identity = node("forall_intro", name="X", sort="prop", body=node(
        "implies_intro", binder="x", premise=p, body=node("hyp_ref", binder="x"),
    ))
    target = node("forall", name="X", sort="prop", body=node(
        "implies", left=p, right=node("forall", name="X", sort="prop", body=q),
    ))
    proof = node("forall_intro", name="X", sort="prop", body=node(
        "implies_intro", binder="p", premise=p, body=node(
            "forall_intro", name="X", sort="prop", body=node(
                "implies_elim", implication=node("forall_elim", proof=identity, term=q),
                premise=node("hyp_ref", binder="p"),
            ),
        ),
    ))
    verify_artifact(import_artifact(bundle(target, proof)), strict=True)
    # Selecting the inner proposition captures a different binder.
    proof["body"]["body"]["body"]["implication"]["term"] = p
    with pytest.raises(LogosProofError, match="type mismatch"):
        verify_artifact(import_artifact(bundle(target, proof)), strict=True)


def test_equality_transport_and_forward_dag_reference():
    a = node("symbol", id="a")
    b = node("symbol", id="b")
    eq = node("eq", left=a, right=b)
    hypothesis = node("hyp_ref", binder="e")
    step1 = node("symm", proof=hypothesis)
    step0 = node("trans", left=hypothesis, right=node("step_ref", index=1))
    step2 = node("eq_subst", equality=node("step_ref", index=0),
                 context=node("eq", left=a, right=node("bound", index=0)),
                 proof=node("refl", term=a))
    proof = node("implies_intro", binder="e", premise=eq, body=node(
        "block", steps=[step0, step1, step2], result=2,
    ))
    target = node("implies", left=eq, right=node("eq", left=a, right=a))
    declarations = [{"id": i, "name": "same", "sort": "prop"} for i in ("a", "b")]
    verify_artifact(import_artifact(bundle(target, proof, declarations=declarations)), strict=True)
    step0["right"]["index"] = 2
    with pytest.raises(LogosProofError, match="cyclic proof block"):
        import_artifact(bundle(target, proof, declarations=declarations))


@pytest.mark.parametrize("fixture", ["dependencies", "unused-invalid-lemma"])
def test_only_reachable_axioms_affect_strict_policy(fixture):
    directory = Path(__file__).resolve().parents[1] / "checker/tests/fixtures/portable"
    artifact = import_artifact((directory / f"{fixture}.logos").read_bytes())
    assert verify_artifact(artifact)
    with pytest.raises(LogosProofError) as denied:
        verify_artifact(artifact, strict=True)
    assert denied.value.details["exit_code"] == 3
    assumptions = denied.value.details["judgment"]["assumptions"]
    assert [(a["id"], a["origin"]) for a in assumptions] == [("A", "declared v1 custom axiom: A")]


def test_invalid_declared_but_unselected_lemma_statement_is_rejected():
    invalid = node("bound", index=0)
    with pytest.raises(LogosProofError, match="out-of-scope index"):
        import_artifact(bundle(
            node("eq", left=node("false"), right=node("false")),
            node("refl", term=node("false")),
            lemmas=[{"id": "unused", "statement": invalid, "proof": node("hyp_ref", binder="x")}],
        ))


def test_duplicate_fields_are_rejected_before_import():
    with pytest.raises(LogosProofError, match="duplicate JSON member"):
        import_artifact(b'{"format":"logos-proof-v1","format":"logos-proof-v1"}')


def test_existential_elimination_rejects_an_escaping_witness():
    from logos.foundation_v2.translate import LegacyTranslator, TypedTerm

    def integer_sort(translator, _sort, _scope):
        return translator.logic.unit(), 0

    def integer_literal(translator, node_, scope):
        assert node_["value"] == "0"
        unit, level = translator.sort("int", scope)
        return TypedTerm(translator.logic.constructor(unit, "intro"), unit, level)

    domain = dict(sort_handlers={"int": integer_sort}, term_handlers={"int": integer_literal})
    x = node("bound", index=0)
    witness = node("int", value="0")
    exists = node("exists", name="x", sort="int", body=node("eq", left=x, right=x))
    introduce = node("exists_intro", goal=exists, witness=witness,
                     proof=node("refl", term=witness))
    conclude = node("exists_elim", proof=introduce, name="x", binder="witness",
                    body=node("refl", term=witness))
    target = node("eq", left=witness, right=witness)
    verify_artifact(import_artifact(bundle(target, conclude),
                                    translator=LegacyTranslator(**domain)), strict=True)
    conclude["body"]["term"] = x
    with pytest.raises(LogosProofError, match="local escapes"):
        import_artifact(bundle(target, conclude), translator=LegacyTranslator(**domain))


def test_book_existential_witnesses_keep_concrete_order_evidence():
    pytest.importorskip("logos.foundation_v2.arithmetic_order")
    Integer, check = logos.Int, logos.check
    exists, lit, theorem = logos.exists, logos.lit, logos.theorem

    @theorem
    def above_four():
        return exists(Integer, lambda x: x > 4)

    @above_four.proof
    def prove_above_four(p):
        return p.witness(5, p.linear(lit(5) > 4))

    @theorem
    def two_claims():
        return exists(Integer, lambda x: x > 4) & (lit(4) < 6)

    @two_claims.proof
    def prove_two_claims(p):
        claim = p.exists(exists(Integer, lambda x: x > 4), 5, p.linear(lit(5) > 4))
        return p.and_intro(claim, p.linear(lit(4) < 6))

    assert check(above_four).certified
    assert check(two_claims).certified

    @theorem
    def four_is_above_four():
        return exists(Integer, lambda x: x > 4)

    @four_is_above_four.proof
    def prove_four_is_above_four(p):
        return p.witness(4, p.linear(lit(4) > 4))

    with pytest.raises(LogosProofError, match="linear arithmetic could not derive"):
        check(four_is_above_four)

    def alter_witness_four(checked):
        document = json.loads(checked.receipt.artifact)

        def visit(value):
            if isinstance(value, dict):
                if value.get("tag") == "global" and value.get("id") == "Positive.last5":
                    value["id"] = "Positive.last4"
                for item in value.values():
                    visit(item)
            elif isinstance(value, list):
                for item in value:
                    visit(item)

        visit(document)
        return json.dumps(document).encode()

    # The same native evidence with the witness changed to four, both alone
    # and under the conjunction, must still fail in the Rust checker.
    for checked in (check(above_four), check(two_claims)):
        with pytest.raises(LogosProofError, match="type mismatch"):
            verify_artifact(alter_witness_four(checked), strict=True)


def test_open_integer_order_cases_fit_native_budget():
    pytest.importorskip("logos.foundation_v2.arithmetic_order")
    a, b = (node("symbol", id=name) for name in ("a", "b"))
    less = node("lt", left=a, right=b)
    not_less = node("not", operand=less)
    not_not_less = node("not", operand=not_less)
    goal = node("implies", left=not_not_less, right=less)
    case = node("hyp_ref", binder="case")
    impossible = node("not_elim", negation=node("hyp_ref", binder="nn"), premise=case)
    proof = node("implies_intro", binder="nn", premise=not_not_less, body=node(
        "or_elim", binder="case", left=case,
        right=node("ex_falso", proof=impossible, conclusion=less),
        proof=node("core_law", id="lt_decidable", args=[a, b]),
    ))
    declarations = [{"id": name, "name": name, "sort": "int"} for name in ("a", "b")]
    raw = bundle(goal, proof, declarations=declarations)
    receipt = verify_artifact(import_artifact(raw), strict=True)
    assert json.loads(receipt.artifact)["format"] == wire.FORMAT

    proof["body"]["proof"]["args"].reverse()
    with pytest.raises(LogosProofError, match="type mismatch"):
        verify_artifact(import_artifact(bundle(goal, proof, declarations=declarations)), strict=True)


def test_signed_induction_preserves_the_legacy_step_premise():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    zero = node("int", value="0")
    i = node("bound", index=0)
    invariant = node("eq", left=zero, right=zero)
    lower = node("not", operand=node("lt", left=i, right=zero))
    goal = node("forall", name="i", sort="int", body=node("implies", left=lower, right=invariant))
    reflexivity = node("refl", term=zero)
    step = node("forall_intro", name="i", sort="int", body=node(
        "implies_intro", binder="lower", premise=lower, body=node(
            "implies_intro", binder="ih", premise=invariant, body=reflexivity,
        ),
    ))
    proof = node("induction", name="i", bound=zero, predicate=invariant, base=reflexivity, step=step)
    verify_artifact(bundle(goal, proof), strict=True)
    step["body"]["premise"] = invariant
    with pytest.raises(LogosProofError, match="type mismatch"):
        verify_artifact(bundle(goal, proof), strict=True)


def test_linear_successor_uses_the_referenced_premise_and_coefficient():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    zero, one = (node("int", value=str(value)) for value in range(2))
    i = node("bound", index=0)
    premise = node("le", left=zero, right=i)
    conclusion = node("le", left=zero, right=node("add", left=i, right=one))
    goal = node("forall", name="i", sort="int", body=node("implies", left=premise, right=conclusion))
    linear = node("linear", conclusion=conclusion, terms=[{"binder": "ih", "coefficient": "1"}])
    proof = node("forall_intro", name="i", sort="int", body=node(
        "implies_intro", binder="ih", premise=premise, body=linear,
    ))
    verify_artifact(bundle(goal, proof), strict=True)
    linear["terms"][0]["coefficient"] = "2"
    with pytest.raises(LogosProofError, match="linear combination"):
        verify_artifact(bundle(goal, proof), strict=True)


def test_public_cli_imports_and_exports_v2(tmp_path):
    import subprocess
    import sys

    fixtures = Path(__file__).resolve().parents[1] / "checker/tests/fixtures/portable"
    source = fixtures / "dependencies.logos"
    artifact = verify_artifact(source.read_bytes()).artifact
    assert json.loads(artifact)["format"] == wire.FORMAT
    assert "declared v1 custom axiom: A" in logos.portable.inspect_artifact(source.read_bytes())

    cli = [sys.executable, "-m", "logos"]
    destination = tmp_path / "proof.logos"
    subprocess.run([*cli, "author", str(source), str(destination)], check=True, capture_output=True)
    assert destination.read_bytes() == artifact
    for path in (source, destination):
        with pytest.raises(LogosProofError) as failure:
            logos.portable.inspect_artifact(path.read_bytes(), strict=True)
        assert failure.value.details["exit_code"] == 3
        for command in ("check", "inspect"):
            result = subprocess.run([*cli, command, "--strict", str(path)], capture_output=True)
            assert result.returncode == 3
            assert not result.stdout


def test_public_program_receipt_replays_through_generic_entry_points(tmp_path):
    import subprocess
    import sys

    from logos.__main__ import _explicit_source

    pytest.importorskip("logos.foundation_v2.receipts_program")

    source = Path(__file__).resolve().parents[1] / "book/examples/declarative_calls.py"
    path = tmp_path / "first.logos"
    with _explicit_source(f"{source}:first") as first:
        assert logos.check(first, strict=True) is first
        receipt = logos.export_proof(first, path)
        assert first.verify(path) == receipt
    assert verify_artifact(path.read_bytes(), strict=True) == receipt
    assert "does not revalidate live source" in logos.portable.inspect_artifact(path.read_bytes())
    cli = [sys.executable, "-m", "logos"]
    result = subprocess.run([*cli, "check", "--strict", str(path)], capture_output=True, check=True)
    assert b"live source was not revalidated" in result.stdout
    result = subprocess.run([*cli, "inspect", str(path)], capture_output=True, check=True)
    assert b"Each theorem was checked by the native foundation checker" in result.stdout


def test_legacy_functions_bind_captures_and_reject_forward_calls():
    symbol = node("symbol", id="P")
    value = node("bound", index=0)
    opaque = {"id": "opaque", "name": "opaque", "params": ["prop"], "result": "prop"}
    opaque_call = node("app", id="opaque", args=[symbol])
    transparent = {"id": "choose", "name": "choose", "params": ["prop"], "result": "prop",
                   "body": opaque_call}
    chosen = node("app", id="choose", args=[value])
    claim = node("eq", left=chosen, right=opaque_call)
    goal = node("forall", name="Q", sort="prop", body=claim)
    proof = node("forall_intro", name="Q", sort="prop", body=node("refl", term=opaque_call))
    declarations = [{"id": "P", "name": "P", "sort": "prop"}]
    verify_artifact(bundle(goal, proof, declarations=declarations,
                           functions=[opaque, transparent]), strict=True)
    with pytest.raises(LogosProofError, match="forward legacy function"):
        verify_artifact(bundle(goal, proof, declarations=declarations,
                               functions=[transparent, opaque]), strict=True)


def test_legacy_unit_sequence_equality_replays_with_checked_provider():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    zero = node("int", value="0")
    empty = node("value", op="empty", args=[])
    goal = node("eq", left=node("len", seq=empty), right=zero)
    proof = node("core_law", id="seq_empty_len", args=[])
    verify_artifact(bundle(goal, proof), strict=True)
    with pytest.raises(LogosProofError, match="wrong argument count"):
        verify_artifact(bundle(goal, {**proof, "args": [zero]}), strict=True)


@pytest.mark.parametrize("literal", ["+1", " 0", "0_0", "١"])
def test_legacy_decimal_import_rejects_invalid_literals(literal):
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    value = node("int", value=literal)
    with pytest.raises(LogosProofError, match="invalid signed decimal integer"):
        verify_artifact(bundle(node("eq", left=value, right=value), node("refl", term=value)))


def _application(term):
    arguments = []
    while term["tag"] == "app":
        arguments.append(term["argument"])
        term = term["function"]
    return term, list(reversed(arguments))


def _contains_global(term, prefix):
    if isinstance(term, dict):
        if term.get("tag") == "global" and term["id"].startswith(prefix):
            return True
        return any(_contains_global(value, prefix) for value in term.values())
    if isinstance(term, list):
        return any(_contains_global(value, prefix) for value in term)
    return False


def _target_sides(artifact):
    document = json.loads(artifact)
    theorem = next(item for item in document["declarations"]
                   if item["id"] == document["target"])
    head, arguments = _application(theorem["type"])
    assert head == {"tag": "global", "id": "logic.Eq.0"}
    assert len(arguments) == 3
    return arguments[1], arguments[2]


def _product_leaves(term):
    arguments = []
    while term["tag"] == "app":
        arguments.append(term["argument"])
        term = term["function"]
    arguments.reverse()
    if term == {"tag": "global", "id": "Int.mul"} and len(arguments) == 2:
        return _product_leaves(arguments[0]) + _product_leaves(arguments[1])
    return 1


def test_legacy_closed_power_keeps_the_source_base_term():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    base = node("add", left=node("int", value="1"), right=node("int", value="1"))
    power = node("pow", base=base, exponent=4)
    value = node("int", value="16")
    target = node("eq", left=power, right=value)
    receipt = verify_artifact(bundle(target, node("refl", term=power)), strict=True)
    left, right = _target_sides(receipt.artifact)
    assert _contains_global(left, "Int.mul")
    assert _contains_global(left, "Int.add")
    assert _product_leaves(left) >= 4
    assert right != left


def test_legacy_power_keeps_the_documented_repeated_product():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    x = node("symbol", id="x")
    power = node("pow", base=x, exponent=2)
    expanded = node("mul", left=node("mul", left=node("int", value="1"), right=x), right=x)
    target = node("eq", left=power, right=expanded)
    declarations = [{"id": "x", "name": "x", "sort": "int"}]
    verify_artifact(bundle(target, node("refl", term=power), declarations=declarations),
                    strict=True)


def test_legacy_power_keeps_zero_exponent_and_negative_base():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    x = node("symbol", id="x")
    zero_power = node("pow", base=x, exponent=0)
    one = node("int", value="1")
    declarations = [{"id": "x", "name": "x", "sort": "int"}]
    verify_artifact(bundle(node("eq", left=zero_power, right=one),
                           node("refl", term=zero_power), declarations=declarations),
                    strict=True)

    negative = node("pow", base=node("neg", operand=node("int", value="2")), exponent=3)
    minus_eight = node("int", value="-8")
    verify_artifact(bundle(node("eq", left=negative, right=minus_eight),
                           node("refl", term=negative)), strict=True)


def test_legacy_power_rejects_resource_exhaustion():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    x = node("symbol", id="x")
    power = node("pow", base=x, exponent=161)
    declarations = [{"id": "x", "name": "x", "sort": "int"}]
    with pytest.raises(LogosProofError, match="power conversion exceeds resource limit"):
        import_artifact(bundle(node("eq", left=power, right=power),
                               node("refl", term=power), declarations=declarations))

    closed = node("pow", base=node("int", value="2"), exponent=65_536)
    with pytest.raises(LogosProofError, match="integer conversion exceeds resource limit"):
        import_artifact(bundle(node("eq", left=closed, right=closed),
                               node("refl", term=closed)))


@pytest.mark.parametrize("exponent", [-1, 2**32])
def test_legacy_power_rejects_out_of_domain_exponents(exponent):
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    x = node("symbol", id="x")
    power = node("pow", base=x, exponent=exponent)
    declarations = [{"id": "x", "name": "x", "sort": "int"}]
    with pytest.raises(LogosProofError, match="invalid unsigned legacy integer"):
        import_artifact(bundle(node("eq", left=power, right=power),
                               node("refl", term=power), declarations=declarations))


def test_legacy_power_rejects_a_wrong_closed_result():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    power = node("pow", base=node("int", value="2"), exponent=4)
    target = node("eq", left=power, right=node("int", value="16"))
    verify_artifact(bundle(target, node("refl", term=power)), strict=True)
    target["right"]["value"] = "15"
    with pytest.raises(LogosProofError, match="type mismatch"):
        verify_artifact(bundle(target, node("refl", term=power)), strict=True)


def test_legacy_power_rejects_a_non_integer_base():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    power = node("pow", base=node("false"), exponent=2)
    with pytest.raises(LogosProofError, match="pow expects int"):
        import_artifact(bundle(node("eq", left=power, right=power),
                               node("refl", term=power)))


@pytest.mark.parametrize("op, sort, selected", [("first", "seq", "xs"), ("second", "int", "n")])
def test_legacy_pair_projections_compute_under_universal_binders(op, sort, selected):
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    xs, n = (node("symbol", id=name) for name in ("xs", "n"))
    pair = node("value", op="pair", args=[xs, n])
    projection = node("value", op=op, args=[pair])
    value = node("symbol", id=selected)
    declarations = [{"id": name, "name": name, "sort": tag}
                    for name, tag in (("xs", "seq"), ("n", "int"))]
    target = node("eq", left=projection, right=value)
    verify_artifact(bundle(target, node("refl", term=value), declarations=declarations), strict=True)


def test_open_addition_congruence_uses_checked_shared_declaration():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    a, b, c = (node("symbol", id=name) for name in ("a", "b", "c"))
    i = node("bound", index=0)
    original = node("add", left=a, right=c)
    changed = node("add", left=b, right=c)
    premise = node("eq", left=a, right=b)
    context = node("eq", left=original, right=node("add", left=i, right=c))
    goal = node("implies", left=premise, right=node("eq", left=original, right=changed))
    proof = node("implies_intro", premise=premise, binder="equal", body=node(
        "eq_subst", equality=node("hyp_ref", binder="equal"), context=context,
        proof=node("refl", term=original),
    ))
    declarations = [{"id": name, "name": name, "sort": "int"} for name in ("a", "b", "c")]
    receipt = verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)
    submitted = json.loads(receipt.artifact)
    assert any(d["id"] == "logic.congr.0.0" and d["kind"] == "theorem"
               for d in submitted["declarations"])
    from logos.foundation_v2.arithmetic import _arithmetic_declarations

    declarations_by_id = {d["id"]: d for d in submitted["declarations"]}
    assert declarations_by_id["Int.add"] == next(
        d for d in _arithmetic_declarations() if d["id"] == "Int.add"
    )
    integer = wire.global_("Int")
    add = wire.global_("Int.add")
    eq = wire.global_("logic.Eq.0")
    x, y, offset = (wire.var(index) for index in (2, 1, 0))
    meaning = wire.app(wire.global_("logic.Implies.0.0"), wire.app(eq, integer, x, y),
                       wire.app(eq, integer, wire.app(add, x, offset), wire.app(add, y, offset)))
    expected = wire.pi(integer, wire.pi(integer, wire.pi(integer, meaning)))
    assert declarations_by_id[submitted["target"]]["type"] == expected


def test_python_verification_submits_only_native_v2_bytes(monkeypatch):
    invoke = logos.portable._checker_invoke
    submitted = []

    def record(executable, arguments, artifact=None):
        if artifact is not None:
            submitted.append(json.loads(artifact)["format"])
        return invoke(executable, arguments, artifact)

    monkeypatch.setattr(logos.portable, "_checker_invoke", record)
    p = node("false")
    goal = node("eq", left=p, right=p)
    verify_artifact(bundle(goal, node("refl", term=p)), strict=True)
    assert submitted == [wire.FORMAT]


def test_legacy_proposition_definition_can_be_used_by_a_logical_eliminator():
    prop = node("symbol", id="P")
    definition = {"id": "both", "name": "both", "params": ["prop"], "result": "prop",
                  "body": node("and", left=prop, right=node("bound", index=0))}
    application = node("app", id="both", args=[prop])
    goal = node("implies", left=application, right=prop)
    proof = node("implies_intro", binder="pair", premise=application, body=node(
        "and_elim_l", proof=node("hyp_ref", binder="pair"),
    ))
    declarations = [{"id": "P", "name": "P", "sort": "prop"}]
    verify_artifact(bundle(goal, proof, functions=[definition], declarations=declarations), strict=True)


def test_linear_contradiction_uses_both_original_bounds():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    integer = node("bound", index=0)
    zero = node("int", value="0")
    lower = node("le", left=zero, right=integer)
    upper = node("lt", left=integer, right=zero)
    false = node("false")
    nested = node("implies", left=lower, right=node("implies", left=upper, right=false))
    goal = node("forall", name="i", sort="int", body=nested)
    terms = [{"binder": name, "coefficient": "1"} for name in ("hi", "lo")]
    proof = node("forall_intro", name="i", sort="int", body=node(
        "implies_intro", binder="lo", premise=lower, body=node(
            "implies_intro", binder="hi", premise=upper, body=node(
                "linear", conclusion=false, terms=terms,
            ),
        ),
    ))
    verify_artifact(bundle(goal, proof), strict=True)
    terms[0]["binder"] = "lo"
    with pytest.raises(LogosProofError, match="strict premise"):
        verify_artifact(bundle(goal, proof), strict=True)


def test_selected_invalid_lemma_rejects_while_unused_body_does_not_affect_replay():
    fixtures = Path(__file__).resolve().parents[1] / "checker/tests/fixtures/portable"
    selected = (fixtures / "selected-invalid-lemma.logos").read_bytes()
    unused = (fixtures / "unused-invalid-lemma.logos").read_bytes()
    assert verify_artifact(unused)
    with pytest.raises(LogosProofError):
        verify_artifact(selected)
    with pytest.raises(LogosProofError) as denied:
        verify_artifact(unused, strict=True)
    assert denied.value.details["exit_code"] == 3
    assert [postulate["id"] for postulate in denied.value.details["judgment"]["assumptions"]] == ["A"]


def test_legacy_recursor_provider_checks_definition_and_base_evidence():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    from logos.foundation_v2.legacy_functions import _call
    from logos.foundation_v2.legacy_math import _legacy_translator
    from logos.foundation_v2.translate import Proof

    zero = node("int", value="0")
    recursor = {"id": "zero", "name": "zero", "params": ["int"], "result": "int",
                "recursor": {"base": zero, "step": zero}}
    call = node("app", id="zero", args=[zero])
    goal = node("eq", left=call, right=zero)
    raw = bundle(goal, node("recursor_base", id="zero"), functions=[recursor])

    def bind(translator, entry, scope, parameters, result):
        (domain, _), = parameters
        output, _ = result
        term = translator.term(entry["recursor"]["base"], scope).term
        function = translator.add(wire.definition(
            "test.recursor", wire.pi(domain, output), wire.lam(domain, term),
        ))
        return function, ()

    def base(translator, evidence, scope):
        result = _call(translator, {**call, "id": evidence["id"]}, scope)
        value = translator.term(zero, scope)
        return Proof(translator._refl(value), translator._equality(result, value.term), 0)

    translator = _legacy_translator(recursor_handler=bind, proof_handlers={"recursor_base": base})
    verify_artifact(import_artifact(raw, translator=translator), strict=True)
    with pytest.raises(LogosProofError, match="no checked native recursor"):
        import_artifact(raw, translator=_legacy_translator(recursor_handler=None))


def test_order_substitution_checks_valid_and_invalid_evidence_for_same_target():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    a, b = (node("symbol", id=name) for name in ("a", "b"))
    i = node("bound", index=0)
    less = node("lt", left=a, right=b)
    equal = node("eq", left=a, right=b)
    goal = node("implies", left=less, right=node("not", operand=equal))
    transport = node("eq_subst", equality=node("hyp_ref", binder="equal"),
                     context=node("lt", left=i, right=b), proof=node("hyp_ref", binder="less"))
    contradiction = node("not_elim", negation=node("core_law", id="lt_irrefl", args=[b]),
                         premise=transport)
    proof = node("implies_intro", binder="less", premise=less, body=node("not_intro", proof=node(
        "implies_intro", binder="equal", premise=equal, body=contradiction,
    )))
    declarations = [{"id": name, "name": name, "sort": "int"} for name in ("a", "b")]
    receipt = verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)
    assert json.loads(receipt.artifact)["format"] == wire.FORMAT
    transport["proof"] = node("hyp_ref", binder="equal")
    with pytest.raises(LogosProofError, match="type mismatch"):
        verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)


def test_source_annotations_invalidate_python_receipt_even_when_native_bytes_match():
    p = logos.var("P", bool)
    proof = logos.prove(p >> p, [intro("p"), assumption()])
    logos.check(proof, strict=True)
    first = proof.receipt
    proof._claim = "A changed author annotation"
    assert proof.receipt is None
    logos.check(proof, strict=True)
    assert proof.receipt.artifact == first.artifact


def test_public_import_checks_recursor_base_and_keeps_calls_opaque():
    pytest.importorskip("logos.foundation_v2.program_recursion")
    zero, negative = (node("int", value=value) for value in ("0", "-1"))
    functions = [{"id": "f", "name": "constant_zero", "params": ["int"], "result": "int",
                  "recursor": {"base": zero, "step": zero}}]
    base = node("eq", left=node("app", id="f", args=[zero]), right=zero)
    proof = node("recursor_base", id="f")
    verify_artifact(bundle(base, proof, functions=functions), strict=True)

    forged = node("eq", left=node("app", id="f", args=[negative]), right=zero)
    with pytest.raises(LogosProofError, match="legacy recursor equality requires explicit"):
        verify_artifact(bundle(forged, node("refl", term=zero), functions=functions), strict=True)


def test_historical_recursor_self_call_must_use_immediate_predecessor():
    pytest.importorskip("logos.foundation_v2.program_recursion")
    zero = node("int", value="0")
    index = node("bound", index=0)
    predecessor = node("bound", index=1)
    step_body = node("app", id="f", args=[predecessor])
    functions = [{"id": "f", "name": "same", "params": ["int"], "result": "int",
                  "recursor": {"base": zero, "step": step_body}}]
    base = node("eq", left=node("app", id="f", args=[zero]), right=zero)
    proof = node("recursor_base", id="f")
    verify_artifact(bundle(base, proof, functions=functions), strict=True)

    step_body["args"] = [index]
    with pytest.raises(LogosProofError, match="away from its predecessor"):
        verify_artifact(bundle(base, proof, functions=functions), strict=True)


def test_legacy_append_singleton_length_replays_the_original_equation():
    from logos.foundation_v2 import sequence

    if not hasattr(sequence, "_sequence_singleton_concat_length_declarations"):
        pytest.skip("install the checked concat length provider")
    left, element = (node("symbol", id=name) for name in ("xs", "elt"))
    right = node("value", op="singleton", args=[element])
    joined = node("value", op="concat", args=[left, right])
    total = node("add", left=node("len", seq=left), right=node("len", seq=right))
    goal = node("eq", left=node("len", seq=joined), right=total)
    proof = node("core_law", id="seq_concat_len", args=[left, right])
    declarations = [{"id": "xs", "name": "xs", "sort": "seq"},
                    {"id": "elt", "name": "elt", "sort": "int"}]
    verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)
    proof["args"].reverse()
    with pytest.raises(LogosProofError, match="no checked native declaration for 'seq_concat_len'|type mismatch"):
        verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)


def test_source_bound_legacy_archive_is_checked_from_cli_and_python(tmp_path):
    import os
    import subprocess
    import sys

    from logos.__main__ import _explicit_source

    pytest.importorskip("logos.foundation_v2.program_first_or_zero")
    archive = os.environ.get("LOGOS_FIRST_OR_ZERO_ARCHIVE")
    if archive is None:
        pytest.skip("set the path to the archived first_or_zero proof")
    source = Path(__file__).resolve().parents[1] / "book/examples/declarative_calls.py"
    selection = f"{source}:first_or_zero"
    raw = Path(archive).read_bytes()
    with pytest.raises(LogosProofError, match="requires its explicit source"):
        verify_artifact(raw)
    with _explicit_source(selection) as function:
        receipt = verify_artifact(raw, strict=True, source=function)
        assert "revalidated the supplied source" in logos.portable.inspect_artifact(raw, source=function)
    native = json.loads(receipt.artifact)
    assert native["target"] == "exact_first_or_zero"
    assert native["program_ref"]
    cli = [sys.executable, "-m", "logos"]
    destination = tmp_path / "first-v2.logos"
    result = subprocess.run([*cli, "author", "--strict", "--source", selection, "-", str(destination)],
                            input=raw, capture_output=True, check=True)
    assert b"live source and obligations were revalidated" in result.stdout
    checked = subprocess.run([*cli, "check", "--strict", str(destination)], capture_output=True, check=True)
    assert b"program reference was not revalidated" in checked.stdout

    malformed = json.loads(raw)
    malformed["proof"]["id"] = "another_program"
    result = subprocess.run([*cli, "check", "--strict", "--source", selection, "-"],
                            input=json.dumps(malformed).encode(), capture_output=True)
    assert result.returncode == 1
    assert b"archive differs" in result.stderr

    changed_source = tmp_path / source.name
    changed_source.write_bytes(source.read_bytes().replace(b"return first(xs)", b"return 0"))
    result = subprocess.run([*cli, "check", "--strict", "--source", f"{changed_source}:first_or_zero", "-"],
                            input=raw, capture_output=True)
    assert result.returncode == 1
    assert b"source differs" in result.stderr


def test_linear_literal_comparisons_check_without_inventing_premises():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    left, right = (node("int", value=value) for value in ("-2", "1"))
    goal = node("lt", left=left, right=right)
    verify_artifact(bundle(goal, node("linear", conclusion=goal, terms=[])), strict=True)
    false = node("lt", left=right, right=left)
    with pytest.raises(LogosProofError, match="linear literal comparison is false"):
        verify_artifact(bundle(false, node("linear", conclusion=false, terms=[])), strict=True)


@pytest.mark.parametrize(("tag", "left", "right"), [
    ("le", node("add", left=node("int", value="18"), right=node("int", value="18")),
     node("int", value="36")),
    ("lt", node("sub", left=node("int", value="20"), right=node("int", value="2")),
     node("int", value="19")),
])
def test_ground_linear_accepts_affine_constant_sides(tag, left, right):
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    goal = node(tag, left=left, right=right)
    verify_artifact(bundle(goal, node("linear", conclusion=goal, terms=[])), strict=True)


@pytest.mark.parametrize(("tag", "left", "right"), [
    ("lt", node("add", left=node("int", value="18"), right=node("int", value="18")),
     node("int", value="36")),
    ("le", node("add", left=node("int", value="18"), right=node("int", value="18")),
     node("int", value="35")),
])
def test_ground_linear_rejects_a_false_affine_comparison(tag, left, right):
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    goal = node(tag, left=left, right=right)
    with pytest.raises(LogosProofError, match="linear literal comparison is false"):
        verify_artifact(bundle(goal, node("linear", conclusion=goal, terms=[])), strict=True)
    # The same normalized constant must not certify the strict version of an
    # equality, or an inequality the affine values do not satisfy.
    with pytest.raises(LogosProofError, match="linear literal comparison is false|type mismatch"):
        verify_artifact(bundle(node("lt", left=node("int", value="36"), right=node("int", value="36")),
                               node("linear", conclusion=goal, terms=[])), strict=True)


def test_unused_generated_eliminators_are_omitted_from_native_evidence():
    from logos.foundation_v2.translate import LegacyTranslator

    false = node("false")
    goal = node("implies", left=false, right=false)
    proof = node("implies_intro", premise=false, binder="absurd", body=node(
        "ex_falso", conclusion=false, proof=node("hyp_ref", binder="absurd"),
    ))
    translator = LegacyTranslator()
    translator.logic.eliminate(translator.logic.false(), 1)
    artifact = import_artifact(bundle(goal, proof), translator=translator)
    receipt = verify_artifact(artifact, strict=True)
    declaration = next(item for item in json.loads(receipt.artifact)["declarations"]
                       if item["id"] == "logic.False")
    assert declaration["eliminators"] == [{"id": "logic.False.elim.0", "sort": 0}]


def test_legacy_concat_right_zero_preserves_the_archived_range_premise():
    pytest.importorskip("logos.foundation_v2.arithmetic_step")
    xs, ys = (node("symbol", id=name) for name in ("xs", "ys"))
    zero = node("int", value="0")
    index = node("add", left=node("len", seq=xs), right=zero)
    joined = node("value", op="concat", args=[xs, ys])
    left = node("nth", seq=joined, index=index)
    right = node("nth", seq=ys, index=zero)
    in_range = node("and", left=node("le", left=zero, right=zero),
                    right=node("lt", left=zero, right=node("len", seq=ys)))
    goal = node("implies", left=in_range, right=node("eq", left=left, right=right))
    proof = node("core_law", id="seq_concat_right_at", args=[xs, ys, zero])
    declarations = [{"id": name, "name": name, "sort": "seq"} for name in ("xs", "ys")]
    verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)


def test_legacy_concat_left_zero_keeps_range_and_argument_order():
    pytest.importorskip("logos.foundation_v2.sequence_structural_laws")
    xs, ys = (node("symbol", id=name) for name in ("xs", "ys"))
    zero = node("int", value="0")
    joined = node("value", op="concat", args=[xs, ys])
    left = node("nth", seq=joined, index=zero)
    right = node("nth", seq=xs, index=zero)
    in_range = node("and", left=node("le", left=zero, right=zero),
                    right=node("lt", left=zero, right=node("len", seq=xs)))
    goal = node("implies", left=in_range, right=node("eq", left=left, right=right))
    proof = node("core_law", id="seq_concat_left_at", args=[xs, ys, zero])
    declarations = [{"id": name, "name": name, "sort": "seq"} for name in ("xs", "ys")]
    verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)


def test_legacy_concat_left_singleton_length_checks_the_full_equation():
    pytest.importorskip("logos.foundation_v2.sequence_structural_laws")
    element, suffix = (node("symbol", id=name) for name in ("elt", "ys"))
    left = node("value", op="singleton", args=[element])
    joined = node("value", op="concat", args=[left, suffix])
    total = node("add", left=node("len", seq=left), right=node("len", seq=suffix))
    goal = node("eq", left=node("len", seq=joined), right=total)
    proof = node("core_law", id="seq_concat_len", args=[left, suffix])
    declarations = [{"id": "elt", "name": "elt", "sort": "int"},
                    {"id": "ys", "name": "ys", "sort": "seq"}]
    receipt = verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)
    submitted = json.loads(receipt.artifact)
    assert "Seq.concatLengthLeftSingleton" not in {item["id"] for item in submitted["declarations"]}


def test_legacy_whole_slice_preserves_the_archived_guards_and_bounds():
    provider = pytest.importorskip("logos.foundation_v2.sequence_structural_laws")
    if not any(item["id"] == "Seq.sliceLengthWhole"
               for item in provider._sequence_structural_law_declarations()):
        pytest.skip("requires the checked whole-slice law")
    xs = node("symbol", id="xs")
    zero = node("int", value="0")
    size = node("len", seq=xs)
    original = node("and", left=node("le", left=zero, right=zero),
                    right=node("le", left=zero, right=size))
    guards = node("and", left=original, right=node("le", left=size, right=size))
    sliced = node("value", op="slice", args=[xs, zero, size])
    length = node("eq", left=node("len", seq=sliced), right=node("sub", left=size, right=zero))
    goal = node("implies", left=guards, right=length)
    proof = node("core_law", id="seq_slice_len", args=[xs, zero, size])
    declarations = [{"id": "xs", "name": "xs", "sort": "seq"}]
    verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)
    with pytest.raises(LogosProofError, match="different logical constructors"):
        verify_artifact(bundle(length, proof, declarations=declarations), strict=True)
    proof["args"][1] = node("int", value="1")
    with pytest.raises(LogosProofError, match="seq_slice_len|type mismatch"):
        verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)


def test_linear_reuses_a_premise_after_normalizing_the_closed_endpoint():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    index = node("bound", index=0)
    zero, one = (node("int", value=value) for value in ("0", "1"))
    premise = node("lt", left=index, right=one)
    bound = node("add", left=zero, right=one)
    conclusion = node("lt", left=index, right=bound)
    goal = node("forall", sort="int", name="i", body=node("implies", left=premise, right=conclusion))
    linear = node("linear", conclusion=conclusion, terms=[{"binder": "upper", "coefficient": "1"}])
    proof = node("forall_intro", sort="int", name="i", body=node(
        "implies_intro", binder="upper", premise=premise, body=linear,
    ))
    verify_artifact(bundle(goal, proof), strict=True)
    bound["right"] = zero
    with pytest.raises(LogosProofError, match="linear combination"):
        verify_artifact(bundle(goal, proof), strict=True)


@pytest.mark.parametrize("coefficient", ["1", "-1"])
@pytest.mark.parametrize("shift", [False, True])
def test_linear_transports_order_from_signed_equality(coefficient, shift):
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    a, b = (node("symbol", id=name) for name in ("a", "b"))
    x, y = (a, b) if coefficient == "1" else (b, a)
    eq = node("eq", left=a, right=b)
    if shift:
        one = node("int", value="1")
        x, y = (node("add", left=operand, right=one) for operand in (x, y))
    order = node("le", left=x, right=y)
    goal = node("implies", left=eq, right=order)
    terms = [{"binder": "e", "coefficient": coefficient}]
    proof = node("implies_intro", binder="e", premise=eq, body=node(
        "linear", conclusion=order, terms=terms,
    ))
    declarations = [{"id": name, "name": name, "sort": "int"} for name in ("a", "b")]
    verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)
    terms[0]["coefficient"] = "-1" if coefficient == "1" else "1"
    with pytest.raises(LogosProofError, match="equality operands do not match"):
        verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)


def test_linear_equality_uses_a_checked_nonnegative_constant_slack():
    pytest.importorskip("logos.foundation_v2.arithmetic_order_dual")
    x = node("symbol", id="x")
    zero, one = (node("int", value=value) for value in ("0", "1"))
    eq = node("eq", left=x, right=zero)
    order = node("le", left=x, right=one)
    goal = node("implies", left=eq, right=order)
    proof = node("implies_intro", binder="e", premise=eq, body=node(
        "linear", conclusion=order, terms=[{"binder": "e", "coefficient": "1"}],
    ))
    declarations = [{"id": "x", "name": "x", "sort": "int"}]
    verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)
    order["right"] = node("int", value="-1")
    with pytest.raises(LogosProofError, match="equality operands do not match"):
        verify_artifact(bundle(goal, proof, declarations=declarations), strict=True)
