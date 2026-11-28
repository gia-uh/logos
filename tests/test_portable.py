import hashlib
import json
import os
import shutil
import subprocess

import pytest

import logos
from logos.foundation_v2 import wire
from logos.foundation_v2.translate import _globals, _spine
from logos.kernel import (
    AndElimL, AndElimR, AndIntro, AxiomRef, CaseAnalysis, ExFalso, HypRef,
    ImpliesElim, ImpliesIntro, NotElim, NotIntro, OrIntroL, OrIntroR,
)
from logos.tactics import (
    apply, assumption, cases, contradiction, exact, have, intro, left, right, split,
)


pytestmark = pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust logos CLI")
def declaration(bundle, name=None):
    return next(item for item in bundle["declarations"] if item["id"] == (name or bundle["target"]))


def conclusion(term):
    while term["tag"] == "lambda":
        term = term["body"]
    return term


@pytest.fixture(autouse=True)
def isolated_capability_measurement(monkeypatch):
    monkeypatch.setattr(logos.portable, "_CAPABILITY_MEASUREMENT", None)


def project_authorized(goal):
    return AndElimR(HypRef("h"))


def project_authenticated(goal):
    return AndElimL(HypRef("h"))


def prepared(kind):
    authenticated = logos.var("Authenticated", bool)
    authorized = logos.var("Authorized", bool)
    statement = (authenticated & authorized) >> authorized
    proof = [intro("h"), project_authorized]
    if kind == "named":
        @logos.theorem
        def authorization():
            return statement

        return authorization.proof(proof)
    return logos.prove(statement, proof)


def _checked_artifact():
    proof = prepared("anonymous")
    logos.check(proof)
    artifact = proof.receipt.artifact
    logos.portable._CAPABILITY_MEASUREMENT = None
    return artifact


@pytest.fixture
def invocations(monkeypatch):
    seen = []
    run = subprocess.run

    def record(argv, **kwargs):
        result = run(argv, **kwargs)
        if argv[1] == "check":
            seen.append((argv, kwargs["input"], result))
        return result

    monkeypatch.setattr(logos.portable.subprocess, "run", record)
    return seen


@pytest.fixture
def checker_calls(monkeypatch):
    calls = []
    run = subprocess.run

    def record(argv, **kwargs):
        result = run(argv, **kwargs)
        calls.append((argv[1], result))
        return result

    monkeypatch.setattr(logos.portable.subprocess, "run", record)
    return calls


def _count(calls, operation):
    return sum(operation == call[0] for call in calls)


@pytest.mark.parametrize("kind", ["named", "anonymous"])
def test_checked_artifact_is_current_for_its_exact_evidence(kind, tmp_path, invocations):
    proof = prepared(kind)
    assert logos.check(proof) is proof
    receipt = logos.export_proof(proof, tmp_path / "checked.logos")
    assert proof.certified
    assert proof.receipt is receipt
    assert (tmp_path / "checked.logos").read_bytes() == receipt.artifact
    assert receipt.artifact_sha256 == hashlib.sha256(receipt.artifact).hexdigest()
    assert len(invocations) == 1
    assert invocations[0][1] == receipt.artifact
    assert invocations[0][2].returncode == 0

    # Mutate the original attachment in place with statement and context fixed.
    proof._proof_spec[1] = project_authenticated
    assert not proof.certified
    with pytest.raises(logos.LogosProofError, match="type mismatch"):
        logos.check(proof)
    assert len(invocations) == 2
    first, wrong = (json.loads(call[1]) for call in invocations)
    assert first["target"] == wrong["target"]
    assert declaration(first)["type"] == declaration(wrong)["type"]
    assert declaration(first)["body"] != declaration(wrong)["body"]
    assert invocations[-1][2].returncode == 1
    assert invocations[-1][2].stdout == b""
    assert not proof.certified
    with pytest.raises(logos.LogosProofError, match="no current Rust verification"):
        logos.export_proof(proof, tmp_path / "wrong.logos")
    assert not (tmp_path / "wrong.logos").exists()
    assert (tmp_path / "checked.logos").read_bytes() == receipt.artifact


@pytest.mark.parametrize("kind", ["named", "anonymous", "automatic"])
@pytest.mark.parametrize("change", ["undeclared", "wrong-sort"])
def test_changed_declaration_context_clears_verification(kind, change, invocations):
    proof = prepared("named" if kind == "automatic" else kind)
    check = logos.prove if kind == "automatic" else logos.check
    assert check(proof).certified
    receipt = proof.receipt

    authenticated, authorized = proof.declarations
    if change == "undeclared":
        proof.declarations = (authorized,)
        diagnostic = "undeclared proposition"
    else:
        authenticated.type = int
        diagnostic = "legacy and expects prop, got int"
    assert not proof.certified
    with pytest.raises(logos.LogosProofError, match=diagnostic):
        check(proof)
    assert proof.receipt is None
    assert declaration(json.loads(receipt.artifact))["type"]["domain"] == wire.universe(0)
    assert len(invocations) == 1  # Ill-scoped or ill-typed input is rejected before native replay.


def test_capability_handshake_is_measured_once_for_an_unchanged_checker(checker_calls):
    logos.check(prepared("anonymous"))
    logos.check(prepared("named"))

    assert [call[0] for call in checker_calls] == ["commands", "check", "check"]
    assert all(result.returncode == 0 for _, result in checker_calls)


@pytest.mark.parametrize("change", ["replace", "modify", "resolve"])
def test_changed_checker_identity_invalidates_capability_measurement(
    change, monkeypatch, tmp_path, checker_calls
):
    source = shutil.which("logos")
    assert source is not None

    def copy(directory):
        directory.mkdir(exist_ok=True)
        target = directory / "logos"
        shutil.copy2(source, target)
        target.chmod(target.stat().st_mode | 0o111)
        return target

    first_directory = tmp_path / "first"
    first = copy(first_directory)
    monkeypatch.setenv("PATH", os.pathsep.join([str(first_directory), os.environ["PATH"]]))
    assert logos.portable._checker_executable() == str(first)

    logos.check(prepared("anonymous"))
    logos.check(prepared("named"))
    assert _count(checker_calls, "commands") == 1

    if change == "replace":
        first.unlink()
        copy(first_directory)
    elif change == "modify":
        info = first.stat()
        os.utime(first, ns=(info.st_atime_ns, info.st_mtime_ns + 1_000_000))
    else:
        second_directory = tmp_path / "second"
        copy(second_directory)
        monkeypatch.setenv(
            "PATH", os.pathsep.join([str(second_directory), os.environ["PATH"]])
        )

    logos.check(prepared("anonymous"))
    assert _count(checker_calls, "commands") == 2
    assert _count(checker_calls, "check") == 3
    assert all(result.returncode == 0 for _, result in checker_calls)


def test_failed_capability_handshake_is_not_cached(monkeypatch):
    artifact = _checked_artifact()
    real_invoke = logos.portable._checker_invoke
    attempts = []
    fail = True

    def scripted(executable, args, data=None):
        nonlocal fail
        if args[:1] == ["commands"]:
            attempts.append(args)
            if fail:
                return subprocess.CompletedProcess(
                    [executable, *args], 1, b"",
                    b'{"protocol_version":1,"status":"error","error":"capabilities unavailable"}',
                )
        return real_invoke(executable, args, data)

    monkeypatch.setattr(logos.portable, "_checker_invoke", scripted)
    with pytest.raises(logos.LogosProofError, match="capabilities unavailable"):
        logos.portable.verify_artifact(artifact)
    assert logos.portable._CAPABILITY_MEASUREMENT is None

    fail = False
    receipt = logos.portable.verify_artifact(artifact)
    assert receipt.artifact == artifact
    assert len(attempts) == 2
    assert logos.portable._CAPABILITY_MEASUREMENT is not None


def test_incompatible_capability_contract_is_not_cached(monkeypatch):
    artifact = _checked_artifact()
    real_invoke = logos.portable._checker_invoke
    attempts = []

    def incompatible(executable, args, data=None):
        if args[:1] == ["commands"]:
            attempts.append(args)
            return subprocess.CompletedProcess(
                [executable, *args], 0,
                json.dumps({
                    "protocol_version": logos.portable.PROTOCOL_VERSION,
                    "proof_formats": ["another-format"],
                    "theories": [logos.portable.THEORY],
                }).encode(),
                b"",
            )
        return real_invoke(executable, args, data)

    monkeypatch.setattr(logos.portable, "_checker_invoke", incompatible)
    for _ in range(2):
        with pytest.raises(logos.LogosProofError, match="does not advertise"):
            logos.portable.verify_artifact(artifact)
    assert len(attempts) == 2
    assert logos.portable._CAPABILITY_MEASUREMENT is None


def test_warm_capability_cache_still_rejects_changed_evidence(checker_calls):
    proof = prepared("anonymous")
    logos.check(proof)
    artifact = proof.receipt.artifact

    document = json.loads(artifact)
    head, arguments = _spine(conclusion(declaration(document)["body"]))
    assert head == wire.global_("logic.And.0.0.elim.0")
    selector = arguments[-2]["body"]["body"]
    assert selector == wire.var(0)
    selector["index"] = 1
    changed = json.dumps(document, separators=(",", ":")).encode() + b"\n"
    with pytest.raises(logos.LogosProofError, match="Rust logos check failed"):
        logos.portable.verify_artifact(changed)

    assert _count(checker_calls, "commands") == 1
    assert _count(checker_calls, "check") == 2
    assert checker_calls[-1][1].returncode == 1
    assert checker_calls[-1][1].stdout == b""

    receipt = logos.portable.verify_artifact(artifact)
    assert receipt.artifact_sha256 == hashlib.sha256(artifact).hexdigest()
    assert _count(checker_calls, "commands") == 1
    assert _count(checker_calls, "check") == 3


@pytest.mark.parametrize("kind", ["named", "anonymous"])
def test_statement_mutation_and_recheck(kind, invocations):
    proof = prepared(kind)
    logos.check(proof)
    old = proof.receipt
    # Mutate the existing statement object, keeping its context and tactics.
    proof.statement.consequent = proof.declarations[0]
    assert not proof.certified
    with pytest.raises(logos.LogosProofError, match="type mismatch"):
        logos.check(proof)
    assert proof.receipt is None
    assert old.artifact_sha256 != hashlib.sha256(invocations[-1][1]).hexdigest()


def test_automatic_replacement_needs_a_new_rust_check(invocations):
    proof = prepared("named")
    logos.prove(proof)
    original = proof.receipt
    evidence = proof._evidence
    proof._evidence = ImpliesIntro(evidence.hyp, evidence.hyp_name, AndElimL(HypRef(evidence.hyp_name)))
    assert not proof.certified
    assert logos.prove(proof).certified
    replacement = proof.receipt
    assert original.artifact == replacement.artifact  # Recompilation normalizes to the same checked term.
    assert len(invocations) == 2
    assert invocations[-1][0][1:] == ["check", "--json", "-"]
    assert invocations[-1][1] == replacement.artifact
    verdict = json.loads(invocations[-1][2].stdout)
    submitted = json.loads(replacement.artifact)
    assert verdict["type"] == declaration(submitted)["type"]
    assert verdict["assumptions"] == []


def test_stale_theorem_flag_does_not_bypass_lemma_verification(invocations):
    dependency = prepared("named")
    logos.check(dependency)
    dependency.__dict__["certified"] = True
    dependency.statement.consequent = dependency.declarations[0]
    assert not dependency.certified
    target = logos.Theorem(dependency.statement, name="via_theorem").proof(apply(dependency))
    with pytest.raises(logos.LogosProofError, match="type mismatch"):
        logos.check(target)
    assert len(invocations) == 2
    assert invocations[-1][2].returncode == 1
    assert not target.certified


def dependency_bundle():
    p, q = logos.vars("P Q", bool)
    axiom = logos.Axiom(p & q, name="A")
    lemma = logos.Theorem(q, name="L").proof(exact(AndElimR(AxiomRef(axiom))))
    target = logos.Theorem(q, name="T").proof(apply(lemma))
    return p, q, axiom, lemma, target


@pytest.mark.parametrize("change", ["axiom-statement", "lemma-attachment", "lemma-term"])
def test_transitive_mutation_clears_current_certification_before_recheck(change, tmp_path, invocations):
    p, q, axiom, lemma, target = dependency_bundle()
    logos.check(lemma)
    logos.check(target)
    original_path = tmp_path / "original.logos"
    original_receipt = logos.export_proof(target, original_path)
    original = json.loads(original_receipt.artifact)
    assert "L" in _globals(declaration(original)["body"])
    assert "A" in _globals(declaration(original, "L")["body"])
    assert declaration(original, "A")["kind"] == "postulate"
    assert len(invocations) == 2
    valid = axiom.statement if change == "axiom-statement" else lemma._evidence
    invalid_term = AndElimL(AxiomRef(axiom))
    if change == "axiom-statement":
        axiom.statement = p & p
    elif change == "lemma-attachment":
        lemma.proof(exact(invalid_term))
    else:
        lemma._evidence = invalid_term

    assert not target.certified
    assert target.receipt is None
    assert len(invocations) == 2
    with pytest.raises(logos.LogosProofError, match="type mismatch"):
        logos.check(target)
    _, rejected, result = invocations[-1]
    assert len(invocations) == 3 and result.returncode == 1
    assert result.stdout == b""
    assert json.loads(result.stderr)["status"] == "error"
    changed = json.loads(rejected)
    assert changed["target"] == original["target"]
    assert declaration(changed) == declaration(original)
    if change == "axiom-statement":
        assert declaration(changed, "A")["type"] != declaration(original, "A")["type"]
    else:
        assert declaration(changed, "L")["body"] != declaration(original, "L")["body"]
    assert not target.certified
    assert original_path.read_bytes() == original_receipt.artifact

    if change == "axiom-statement":
        axiom.statement = valid
    elif change == "lemma-attachment":
        lemma.proof(exact(valid))
    else:
        lemma._evidence = valid
    assert not target.certified
    logos.check(target)
    assert len(invocations) == 4 and invocations[-1][2].returncode == 0
    assert target.certified
    assert target.receipt is not original_receipt
    assert target.receipt.artifact == original_receipt.artifact == invocations[-1][1]
    assert target.receipt.artifact_sha256 == original_receipt.artifact_sha256


def test_apply_accepts_an_axiom_and_automatic_proof_accepts_a_lemma_hint(invocations):
    _, q, axiom, lemma, target = dependency_bundle()
    axiom.certified = True  # Author flags cannot certify anything.
    direct = logos.prove(axiom.statement, [apply(axiom)])
    logos.check(direct)
    assert "A" in _globals(declaration(json.loads(direct.receipt.artifact))["body"])
    assert not lemma.certified
    assert logos.prove(target, hints=[lemma]).certified
    assert not lemma.certified  # Target check validates reachable lemma evidence, not the lemma object.
    verdict = json.loads(invocations[-1][2].stdout)
    assert [item["id"] for item in verdict["assumptions"]] == ["A"]
    assert verdict["type"]["body"]["body"] == wire.var(1)

    pair = logos.prove(q & q, [split(), [apply(lemma)], [apply(lemma)]])
    logos.check(pair)
    bundle = json.loads(pair.receipt.artifact)
    assert sum(item["id"] == "L" and item["kind"] == "theorem" for item in bundle["declarations"]) == 1
    assert sum(item["kind"] == "postulate" for item in bundle["declarations"]) == 1
    _, arguments = _spine(conclusion(declaration(bundle)["body"]))
    assert arguments[-2] == arguments[-1] and "L" in _globals(arguments[-1])
    assert [item["id"] for item in json.loads(invocations[-1][2].stdout)["assumptions"]] == ["A"]


def test_missing_lemma_proof_cannot_become_an_assumption(invocations):
    _, q, _, lemma, _ = dependency_bundle()
    missing = logos.Theorem(q, name="missing")
    missing.__dict__["certified"] = True
    target = logos.prove(q, [apply(missing)])
    with pytest.raises(logos.LogosProofError, match="has no proof attached"):
        logos.check(target)
    with pytest.raises(logos.LogosProofError, match="unsupported portable proof term AxiomRef"):
        logos.check(logos.prove(q, [exact(AxiomRef(missing))]))
    assert not invocations
    assert not target.certified

    lemma.proof(apply(lemma))
    with pytest.raises(logos.LogosProofError, match="cyclic theorem reference"):
        logos.check(logos.prove(q, [apply(lemma)]))
    assert not invocations


def test_conflicting_dependency_ids_are_rejected(invocations):
    _, _, axiom, lemma, target = dependency_bundle()
    axiom.name = lemma.name
    with pytest.raises(logos.LogosProofError, match="duplicate portable ID 'L'"):
        logos.check(target)
    assert not invocations
    assert not target.certified


def test_local_apply_is_scoped_and_checks(invocations):
    a = logos.var("Authenticated", bool)
    proof = logos.prove(a >> a, [intro("h"), apply("h")])
    assert logos.check(proof).certified
    expected = wire.pi(wire.universe(0), wire.app(wire.global_("logic.Implies.0.0"), wire.var(0), wire.var(0)))
    assert json.loads(invocations[-1][2].stdout)["type"] == expected
    outside = logos.prove(a, [exact(HypRef("h"))])
    with pytest.raises(logos.LogosProofError, match="out-of-scope reference"):
        logos.check(outside)
    assert not outside.certified


def test_recheck_fails_closed_without_the_executable(monkeypatch):
    proof = logos.check(prepared("named"))
    monkeypatch.setenv("PATH", "")
    with pytest.raises(logos.LogosProofError, match="not found on PATH"):
        logos.check(proof)
    assert not proof.certified


def test_recheck_rejects_an_unsupported_protocol(monkeypatch, tmp_path):
    proof = logos.check(prepared("named"))
    incompatible = tmp_path / "logos"
    incompatible.write_text('#!/bin/sh\nprintf \'%s\\n\' \'{"protocol_version":99}\'\n')
    incompatible.chmod(0o755)
    monkeypatch.setenv("PATH", str(tmp_path))
    with pytest.raises(logos.LogosProofError, match="unsupported Rust logos commands protocol"):
        logos.check(proof)
    assert not proof.certified


def test_installed_case_tactics_discharge_both_disjuncts(invocations):
    p, q = logos.vars("P Q", bool)
    proof = logos.prove((p | q) >> (q | p), [
        intro("sum"), cases("sum", "branch"),
        [right(q), assumption()], [left(p), assumption()],
    ])
    assert logos.check(proof).certified
    bundle = json.loads(invocations[-1][1])
    split_term = conclusion(declaration(bundle)["body"])
    head, arguments = _spine(split_term)
    assert head == wire.global_("logic.Or.cases.0.0.0")
    assert "logic.Or.0.0.right" in _globals(arguments[-3])
    assert "logic.Or.0.0.left" in _globals(arguments[-2])


def test_installed_negation_and_forward_implication_tactics(invocations):
    p, q, r = logos.vars("P Q R", bool)
    negated = logos.prove((p >> ~q) >> (p >> ~q), [
        intro("refute", "p", "q"), contradiction(),
    ])
    assert logos.check(negated).certified
    body = conclusion(declaration(json.loads(invocations[-1][1]))["body"])
    head, arguments = _spine(body)
    assert head == wire.var(2)
    assert arguments == (wire.var(1), wire.var(0))

    forward = logos.prove(logos.chain(p >> q, p, q), [
        intro("impl", "p"), have("q", "impl", "p"), assumption(),
    ])
    assert logos.check(forward).certified

    explosive = logos.prove(logos.chain(~(p & q), p, q, r), [
        intro("not_both", "p", "q"), contradiction(),
    ])
    assert logos.check(explosive).certified
    body = conclusion(declaration(json.loads(invocations[-1][1]))["body"])
    assert {"logic.False.elim.0", "logic.And.0.0.intro"} <= _globals(body)

    absurd = logos.prove(logos.lit(False) >> p, [intro("absurd"), contradiction()])
    assert logos.check(absurd).certified


@pytest.mark.parametrize("mistake,diagnostic,native", [
    ("leak", "out-of-scope reference", False),
    ("missing-case", "out-of-scope reference", False),
    ("case-mismatch", "type mismatch", True),
    ("case-source", "expected Or evidence", False),
    ("not-intro", "type mismatch", True),
    ("not-elim", "type mismatch", True),
    ("ex-falso", "different logical constructors", False),
    ("missing-falsehood", "out-of-scope reference", False),
    ("implication", "type mismatch", True),
    ("or-sort", "expected a proposition", False),
])
def test_installed_checker_rejects_bogus_logic_evidence(mistake, diagnostic, native, invocations):
    p, q = logos.vars("P Q", bool)
    branch = HypRef("branch")
    flip_cases = CaseAnalysis(
        HypRef("sum"), "branch", OrIntroR(q, branch), OrIntroL(branch, p),
    )
    bad = {
        "leak": ((q | p) & p, AndIntro(flip_cases, branch)),
        "missing-case": (q | p, CaseAnalysis(HypRef("sum"), "branch", branch, HypRef("missing"))),
        "case-mismatch": (p, CaseAnalysis(HypRef("sum"), "branch", branch, branch)),
        "case-source": (p, CaseAnalysis(HypRef("p"), "branch", branch, branch)),
        "not-intro": (~p, NotIntro(ImpliesIntro(p, "h", HypRef("h")))),
        "not-elim": (logos.lit(False), NotElim(HypRef("not_p"), HypRef("q"))),
        "ex-falso": (q, ExFalso(HypRef("not_p"), q)),
        "missing-falsehood": (q, ExFalso(HypRef("missing"), q)),
        "implication": (p, ImpliesElim(ImpliesIntro(p, "h", HypRef("h")), HypRef("q"))),
        "or-sort": (p | q, OrIntroL(HypRef("p"), logos.lit(0))),
    }
    conclusion, term = bad[mistake]
    with pytest.raises(logos.LogosProofError, match=diagnostic):
        logos.check(logos.prove(logos.chain(p | q, p, q, ~p, conclusion), [
            intro("sum", "p", "q", "not_p"), exact(term),
        ]))
    if native:
        assert invocations[-1][2].returncode == 1
        assert not invocations[-1][2].stdout
    else:
        assert not invocations


def test_closed_existential_accepts_convertible_evidence():
    goal = logos.exists(int, lambda y: y == 3)
    proof = logos.prove(goal, [logos.tactics.witness(logos.lit(1) + 2), logos.tactics.eval_()])
    assert logos.check(proof).certified


def test_witness_substitution_preserves_outer_variable_under_nested_binders(tmp_path):
    # Both universals have the same display label in the statement.
    goal = logos.forall(int, lambda x: logos.exists(int, lambda y: logos.forall(
        int, lambda x: logos.exists(int, lambda z: (z == y) & (x == x))
    )))

    def choose_from_outer_x(goal):
        return logos.tactics.witness(goal.context["x"] + 1)(goal)

    proof = logos.prove(goal, [
        intro("x"), choose_from_outer_x, intro("inner"), choose_from_outer_x, split(),
        [logos.tactics.refl()], [logos.tactics.refl()],
    ])
    assert logos.check(proof).certified
    path = tmp_path / "nested.logos"
    logos.export_proof(proof, path)
    args = ["logos", "inspect", "--strict"]
    trace = json.loads(subprocess.check_output([*args, "--json", path], text=True))
    theorem = declaration(json.loads(path.read_bytes()))
    outer_constructor, outer = _spine(theorem["body"]["body"])
    inner_constructor, inner = _spine(outer[3]["body"])
    assert outer_constructor == inner_constructor == wire.global_("logic.Exists.0.0.intro")
    assert outer[0] == inner[0] == wire.global_("Int")
    assert _spine(outer[2])[1][0] == wire.var(0)
    assert _spine(inner[2])[1][0] == wire.var(1)
    assert trace["type"] == theorem["type"] and trace["assumptions"] == []
    markdown = proof.inspect()
    assert "# Checked foundation proof" in markdown
    assert "## Reachable postulates\n\nNone." in markdown


@pytest.mark.parametrize(("value", "diagnostic"), [
    (logos.lit(False), "type mismatch"),
    (logos.lit(2), "type mismatch"),
])
def test_python_rejects_unchecked_witness_evidence(value, diagnostic, invocations):
    from logos.kernel import Refl

    goal = logos.exists(int, lambda y: y == 1)
    proof = logos.prove(goal, [logos.tactics.witness(value), exact(Refl(logos.lit(1)))])
    with pytest.raises(logos.LogosProofError, match=diagnostic):
        logos.check(proof)
    assert invocations[-1][2].returncode == 1
    assert not proof.certified
