import json
import os
from pathlib import Path

import pytest

from book.examples.binary_search import binary_search
from book.examples.declarative_calls import first_or_zero
from logos import function
from logos.expr import ForallNode, Implies
from logos.foundation_v2.programs import _source_obligations
from logos.foundation_v2.receipts import (
    _ObligationEvidence, _ObligationReplayError, _check_obligation,
)


@function
def constant() -> int:
    return 7


def test_regenerate_program_conditions_and_callees():
    search, = _source_obligations(binary_search)
    assert tuple(search.conditions) == (
        "loop0.preserve.below_cut", "loop0.preserve.above_cut",
        "loop0.preserve.keeps_order", "loop0.preserve.bounds",
        "loop0.preserve.answer_or_searching", "loop0.exit",
        "loop0.variant_nonnegative.remaining",
        "loop0.variant_decreases.remaining", "read0", "read1", "main",
    )
    callee, caller = _source_obligations(first_or_zero)
    assert callee.name == "first"
    assert tuple(callee.conditions) == ("read0", "main")
    assert tuple(caller.conditions) == ("call0.requires.nonempty", "main")
    assert callee.source_ref != caller.source_ref
    assert _source_obligations(first_or_zero)[1].source_ref == caller.source_ref


def test_trivial_postcondition_is_still_an_implication():
    plan, = _source_obligations(constant)
    assert isinstance(plan.contract, ForallNode)
    assert isinstance(plan.contract.body, Implies)


def test_strict_foundation_replay_checks_target_type_and_source(tmp_path):
    checker = os.environ.get("LOGOS_FOUNDATION_CHECKER")
    if checker is None:
        pytest.skip("set LOGOS_FOUNDATION_CHECKER to the installed foundation checker")
    fixture = Path(__file__).resolve().parents[1] / "checker/tests/fixtures/foundation/dependent-identity.json"
    artifact = json.loads(fixture.read_bytes())
    expected_type = artifact["declarations"][-1]["type"]
    artifact["program_ref"] = "python:example:source-digest"

    def replay(value, expected=expected_type, source_ref=artifact["program_ref"]):
        return _check_obligation(
            "main", _ObligationEvidence(json.dumps(value).encode(), "identity", expected),
            checker=Path(checker), cwd=tmp_path, source_ref=source_ref,
        )

    assert json.loads(replay(artifact).judgment_json)["assumptions"] == []
    with pytest.raises(_ObligationReplayError, match="differs"):
        replay(artifact, source_ref="python:mutant:different-source")
    with pytest.raises(_ObligationReplayError, match="differs"):
        replay(artifact, expected={"tag": "universe", "level": 0})
    artifact["declarations"][-1]["body"] = {"tag": "var", "index": 99}
    with pytest.raises(_ObligationReplayError, match="exited 1"):
        replay(artifact)


def test_legacy_production_loop_keeps_target_and_checks_dynamic_divisors():
    from book.examples.punycode_adapt import adapt
    from logos.helpers import structural_eq

    chapter = Path(__file__).resolve().parents[1] / "book/chapters/13-production-contract.md"
    declaration = next(
        block for block in chapter.read_text().split("```")
        if "@logos.theorem(about=adapt)" in block
    ).partition("\n")[2]
    namespace = {"__name__": "frozen_production_contract"}
    declaration = declaration.replace("from examples.punycode_adapt import adapt", "")
    namespace["adapt"] = adapt
    exec(declaration, namespace)
    theorem = namespace["adapt_bias_nonnegative"]
    plan, = _source_obligations(theorem)
    assert structural_eq(theorem.statement, plan.contract)
    assert tuple(plan.conditions) == (
        "loop0.preserve", "loop0.exit", "loop0.variant_nonnegative",
        "loop0.variant_decreases", "main", "division0.nonzero",
        "division1.nonzero", "division2.nonzero",
    )


@function
def signed_quotient() -> int:
    return -7 // 2


@signed_quotient.ensures
def python_floor(*, result):
    return result == -4


@function
def unknown_divisor(value: int, divisor: int) -> int:
    return value // divisor


def test_literal_negative_division_and_variable_definedness():
    from logos.expr import Div, Eq, Not

    static, = _source_obligations(signed_quotient)
    assert signed_quotient() == -4
    assert tuple(static.conditions) == ("main",)
    goal = static.conditions["main"]
    while isinstance(goal, ForallNode):
        goal = goal.body
    assert isinstance(goal.consequent.left, Div)
    assert goal.consequent.right.value == -4

    dynamic, = _source_obligations(unknown_divisor)
    guard = dynamic.conditions["division0.nonzero"]
    while isinstance(guard, ForallNode):
        guard = guard.body
    assert isinstance(guard.consequent, Not)
    assert isinstance(guard.consequent.operand, Eq)
    assert guard.consequent.operand.left.name == "divisor"
    assert guard.consequent.operand.right.value == 0
    with pytest.raises(ZeroDivisionError):
        unknown_divisor(1, 0)


def test_source_code_mutation_invalidates_generated_conditions(monkeypatch):
    from logos.contracts import LogosContractError

    _source_obligations(signed_quotient)
    monkeypatch.setattr(signed_quotient, "__code__", (lambda: -3).__code__)
    with pytest.raises(LogosContractError, match="code object"):
        _source_obligations(signed_quotient)


def test_signed_floor_source_proves_exact_vc_and_rejects_truncation(tmp_path):
    checker = os.environ.get("LOGOS_FOUNDATION_CHECKER")
    if checker is None:
        pytest.skip("set LOGOS_FOUNDATION_CHECKER to the installed foundation checker")
    wire = pytest.importorskip("logos.foundation_v2.wire")
    translator_module = pytest.importorskip("logos.foundation_v2.translate")
    arithmetic = pytest.importorskip("logos.foundation_v2.arithmetic")

    from logos.foundation_v2.programs import _check_program
    from logos.kernel import Refl
    from logos.portable import artifact_bytes

    from book.examples.graph_reachability import example_graph, goal_answer
    from logos.foundation_v2.graphs import _elaborate_finite_claim, _graph_claim
    from logos.foundation_v2.receipts import _check_regenerated_claim

    integer = wire.global_("Int")
    programs = []

    def literal(value):
        return translator_module.TypedTerm(arithmetic._int_literal(value), integer, 0)

    def unary(translator, node, scope):
        arg = translator.term(node["operand"], scope)
        return translator_module.TypedTerm(
            wire.app(wire.global_("Int.neg"), arg.term), integer, 0,
        )

    def divide(translator, node, scope):
        arguments = [translator.term(node[key], scope).term for key in ("left", "right")]
        return translator_module.TypedTerm(
            wire.app(wire.global_("Int.div"), *arguments), integer, 0,
        )

    def certificate(answer):
        def elaborate(name, goal, source_ref):
            legacy = json.loads(artifact_bytes(name, goal, (), Refl(goal)))
            translator = translator_module.LegacyTranslator(
                sort_handlers={"int": lambda *_: (integer, 0)},
                term_handlers={
                    "int": lambda _, node, __: literal(int(node["value"])),
                    "neg": unary, "div": divide,
                },
            )
            required = arithmetic._required_declarations(
                arithmetic._arithmetic_declarations(),
                ["Int.div", "Int.neg"],
            )
            for entry in required:
                translator.add(entry)
            target, _ = translator.formula(legacy["target"], translator_module.Scope())
            premise = target["body"]["function"]["argument"]
            proof = wire.lam(integer, wire.lam(premise, translator._refl(literal(answer))))
            translator.add(wire.theorem(name, target, proof))
            data = wire.encode(list(translator.declarations.values()), name, program_ref=source_ref)
            programs.append(data)
            return _ObligationEvidence(data, name, target)
        return elaborate

    options = {"checker": Path(checker), "cwd": tmp_path}
    receipt, = _check_program(signed_quotient, certificate(-4), **options)
    checked, = receipt.obligations
    assert json.loads(checked.judgment_json)["assumptions"] == []
    with pytest.raises(_ObligationReplayError, match="exited 1"):
        _check_program(signed_quotient, certificate(-3), **options)

    graph = example_graph()
    finite = json.loads(_elaborate_finite_claim(_graph_claim(graph, goal_answer(graph))))
    signed = json.loads(programs[0])
    declarations = {entry["id"]: entry for entry in finite["declarations"]}
    for entry in signed["declarations"]:
        assert declarations.setdefault(entry["id"], entry) == entry
    left = declarations[finite["target"]]
    right = declarations[signed["target"]]
    pair = wire.global_("logic.And.0.0")
    arguments = (left["type"], right["type"])
    mixed = wire.theorem(
        "finite_and_signed_floor", wire.app(pair, *arguments),
        wire.app(wire.global_("logic.And.0.0.intro"), *arguments,
                 wire.global_(left["id"]), wire.global_(right["id"])),
    )
    data = wire.encode([*declarations.values(), mixed], mixed["id"])
    _check_regenerated_claim(data, data, **options)


def test_first_callee_proofs_replay_each_real_source_obligation(tmp_path):
    checker = os.environ.get("LOGOS_FOUNDATION_CHECKER")
    if checker is None:
        pytest.skip("set LOGOS_FOUNDATION_CHECKER to the installed foundation checker")
    pytest.importorskip("logos.foundation_v2.translate")
    pytest.importorskip("logos.foundation_v2.arithmetic_order")

    from book.examples.declarative_calls import first
    from logos.foundation_v2.programs import _check_program
    from logos.foundation_v2.programs_translation import _elaborate_program_obligation

    receipt, = _check_program(
        first, _elaborate_program_obligation, checker=Path(checker), cwd=tmp_path,
    )
    assert tuple(checked.name for checked in receipt.obligations) == ("read0", "main")
    for checked in receipt.obligations:
        assert json.loads(checked.judgment_json)["assumptions"] == []


@function
def read_after_branch(xs: list[int], branch: int) -> int:
    index = 0
    if branch == 0:
        index = 1
    else:
        index = 0
    return xs[index]


@read_after_branch.requires
def has_one(xs):
    import logos

    return 0 < logos.length(xs)


def test_read_after_branch_checks_assigned_index_on_each_path():
    from logos.proofs import ProofSearchError, prove_condition

    plan, = _source_obligations(read_after_branch)
    assert prove_condition(plan.conditions["read0"]) is not None
    path_goals = [goal for name, goal in plan.conditions.items() if name.startswith("read_path")]
    assert len(path_goals) == 2
    with pytest.raises(ProofSearchError):
        prove_condition(path_goals[0])
    assert read_after_branch([4], 1) == 4
    with pytest.raises(IndexError):
        read_after_branch([4], 0)


def test_complete_branch_examples_keep_exact_source_contracts(tmp_path, monkeypatch):
    checker = os.environ.get("LOGOS_FOUNDATION_CHECKER")
    if checker is None:
        pytest.skip("set LOGOS_FOUNDATION_CHECKER to the installed foundation checker")
    pytest.importorskip("logos.foundation_v2.translate")
    pytest.importorskip("logos.foundation_v2.arithmetic_order")

    from examples.branch_contract import step, step_at_zero
    from examples.order_contract import minimum_else, minimum_then
    from logos.contracts import LogosContractError
    from logos.foundation_v2.programs_translation import _elaborate_source_contract

    for theorem in (step_at_zero, minimum_then, minimum_else):
        source_ref, evidence = _elaborate_source_contract(theorem)
        result = _check_obligation(
            theorem.name, evidence, source_ref=source_ref, checker=Path(checker), cwd=tmp_path,
        )
        assert json.loads(result.judgment_json)["assumptions"] == []
    monkeypatch.setattr(step, "__code__", (lambda x: x + 2).__code__)
    with pytest.raises(LogosContractError, match="is not bound to"):
        _elaborate_source_contract(step_at_zero)


@function
def echo_input(x: int) -> int:
    return x


@echo_input.ensures
def echo_matches(x, *, result):
    return result == x


@function
def invoke_echo(x: int) -> int:
    return echo_input(x)


@invoke_echo.ensures
def echo_result(x, *, result):
    return result == x


def test_call_result_symbol_is_bound_without_a_postulate(tmp_path):
    checker = os.environ.get("LOGOS_FOUNDATION_CHECKER")
    if checker is None:
        pytest.skip("set LOGOS_FOUNDATION_CHECKER to the installed foundation checker")
    pytest.importorskip("logos.foundation_v2.translate")
    pytest.importorskip("logos.foundation_v2.arithmetic_order")

    from logos.foundation_v2.programs import _check_program
    from logos.foundation_v2.programs_translation import _elaborate_program_obligation

    callee, caller = _check_program(
        invoke_echo, _elaborate_program_obligation, checker=Path(checker), cwd=tmp_path,
    )
    assert tuple(item.name for item in callee.obligations) == ("main",)
    assert tuple(item.name for item in caller.obligations) == ("call0.requires", "main")
    judgment = json.loads(caller.obligations[-1].judgment_json)
    assert judgment["assumptions"] == []
    assert judgment["type"]["domain"] == {
        "tag": "pi", "domain": {"tag": "global", "id": "Int"},
        "body": {"tag": "global", "id": "Int"},
    }


def test_program_replay_rejects_redefined_global_with_same_type_and_valid_proof(tmp_path):
    checker = os.environ.get("LOGOS_FOUNDATION_CHECKER")
    if checker is None:
        pytest.skip("set LOGOS_FOUNDATION_CHECKER to the installed foundation checker")
    wire = pytest.importorskip("logos.foundation_v2.wire")
    arithmetic = pytest.importorskip("logos.foundation_v2.arithmetic")
    pytest.importorskip("logos.foundation_v2.arithmetic_order")

    from book.examples.declarative_calls import first
    from logos.foundation_v2.programs import _check_program
    from logos.foundation_v2.programs_translation import _elaborate_program_obligation
    from logos.foundation_v2.receipts import _check_regenerated_claim

    plan, = _source_obligations(first)
    candidates = {
        (plan.source_ref, name): _elaborate_program_obligation(name, goal, plan.source_ref).artifact
        for name, goal in plan.conditions.items()
    }
    options = {"checker": Path(checker), "cwd": tmp_path}
    assert _check_program(first, candidates=candidates, **options)
    key = (plan.source_ref, "main")
    bundle = json.loads(candidates[key])
    definition = next(entry for entry in bundle["declarations"] if entry["id"] == "Seq.nth")
    definition["body"] = wire.lam(
        wire.global_("Seq"), wire.lam(wire.global_("Int"), arithmetic._int_literal(0)),
    )
    candidate = wire.encode(bundle["declarations"], bundle["target"], program_ref=plan.source_ref)
    check = _check_regenerated_claim(candidate, candidate, **options)
    assert json.loads(check.judgment_json)["assumptions"] == []
    candidates[key] = candidate
    with pytest.raises(_ObligationReplayError, match="environment differs"):
        _check_program(first, candidates=candidates, **options)


@function
def short_circuit_division(divisor: int) -> int:
    if divisor == 0 or 1 // divisor == 1:
        return 1
    else:
        return 0


def test_division_definedness_respects_short_circuiting():
    from logos.proofs import prove_condition

    plan, = _source_obligations(short_circuit_division)
    assert short_circuit_division(0) == 1
    assert prove_condition(plan.conditions["division0.nonzero"]) is not None
