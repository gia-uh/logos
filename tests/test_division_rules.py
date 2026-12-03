"""Floor-division laws and the fragments a production contract needs."""

import shutil
import subprocess

import pytest

import logos
from logos import tactics as t
from logos.core_laws import law_statement
from logos.expr import Div, Eq, ForallNode, Implies, Le, Lit, Lt, Mul, Var
from logos.goal import Goal
from logos.kernel import Refl
from logos.helpers import structural_eq
from logos.portable import artifact_bytes, statement_declarations
from logos.runner import run

CHECKER = shutil.which("logos")
requires_checker = pytest.mark.skipif(CHECKER is None, reason="install the Rust logos CLI")


def halve(n: int, flag: int) -> int:
    if flag:
        n //= 2
    else:
        n //= 3
    while n > 10:
        n = n // 2
    return n


@logos.theorem(about=halve)
def halve_nonnegative(n, flag, *, result):
    from logos.expr import Var
    return logos.program_contract(
        requires=(Lit(0) <= n),
        ensures=(Lit(0) <= result),
        invariant=(Lit(0) <= n),
        variant=n,
    )


def test_division_schemas_are_explicit():
    a, b = Var("a", int), Var("b", int)
    assert structural_eq(
        law_statement("div_nonneg", (a, b)),
        Implies(Le(Lit(0), a), Implies(Lt(Lit(0), b), Le(Lit(0), Div(a, b)))),
    )
    assert structural_eq(
        law_statement("div_lt", (a, b)),
        Implies(Lt(Lit(0), a), Implies(Lt(Lit(1), b), Lt(Div(a, b), a))),
    )
    assert structural_eq(
        law_statement("mul_nonneg", (a, b)),
        Implies(Le(Lit(0), a), Implies(Le(Lit(0), b), Le(Lit(0), Mul(a, b)))),
    )


def test_order_tactic_emits_the_division_law():
    statement = logos.forall(
        int, int, lambda a, b: (Lit(0) < a) >> ((Lit(1) < b) >> (Div(a, b) < a))
    )
    evidence = run(Goal({}, statement), [t.intro("a", "b", "h1", "h2"), t.order("div_lt")])
    artifact = artifact_bytes(
        "div_lt_tactic", statement, statement_declarations(statement), evidence
    )
    assert b'"id":"div_lt"' in artifact or b'"id": "div_lt"' in artifact


def test_augmented_assignment_and_a_bare_integer_flag():
    halve_nonnegative.check()
    assert halve_nonnegative.certified
    assert "loop0.preserve" in halve_nonnegative.program.obligations


@requires_checker
def test_the_halve_certificate_verifies_strictly(tmp_path):
    halve_nonnegative.check()
    artifact = tmp_path / "halve.logos"
    logos.export_proof(halve_nonnegative, artifact)
    result = subprocess.run(
        [CHECKER, "check", "--strict", str(artifact)],
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, result.stderr
    assert "Verified with 0 custom axioms" in result.stdout

@logos.theorem(about=halve)
def halve_trivially_true(n, flag, *, result):
    return logos.program_contract(
        requires=(Lit(0) <= n),
        ensures=(Lit(0) == Lit(0)),
        invariant=(Lit(0) <= n),
        variant=n,
    )


def _contract_body(statement):
    body = statement
    while isinstance(body, ForallNode):
        body = body.body
    return body


@requires_checker
def test_a_trivial_ensures_keeps_the_call_implication(tmp_path):
    # The postcondition 0 = 0 must stay behind the equality with the call.
    # Dropping the implication would assert every result equals halve(n, flag).
    halve_trivially_true.check()
    assert halve_trivially_true.certified
    body = _contract_body(halve_trivially_true.statement)
    assert isinstance(body, Implies)
    assert isinstance(body.consequent, Implies)
    assert structural_eq(body.consequent.consequent, Eq(Lit(0), Lit(0)))

    artifact = tmp_path / "trivial_ensures.logos"
    logos.export_proof(halve_trivially_true, artifact)
    result = subprocess.run(
        [CHECKER, "check", "--strict", str(artifact)],
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, result.stderr
    assert "Verified with 0 custom axioms" in result.stdout


@requires_checker
def test_literal_division_floors_like_python():
    cases = [(-7, 2, -4), (7, -2, -4), (-7, -2, 3), (7, 2, 3), (-1, 2, -1), (1, -2, -1)]
    for dividend, divisor, quotient in cases:
        theorem = logos.Theorem(
            Eq(Div(Lit(dividend), Lit(divisor)), Lit(quotient)),
            name=f"floor_{dividend}_{divisor}",
        )
        logos.check(theorem.proof(lambda goal: Refl(Lit(quotient))))

    for dividend, divisor, truncated in [(-7, 2, -3), (7, -2, -3), (-1, 2, 0), (1, -2, 0)]:
        theorem = logos.Theorem(
            Eq(Div(Lit(dividend), Lit(divisor)), Lit(truncated)),
            name=f"truncated_{dividend}_{divisor}",
        )
        with pytest.raises(logos.LogosProofError, match="proof conclusion mismatch"):
            logos.check(theorem.proof(lambda goal: Refl(Lit(truncated))))


@requires_checker
def test_floor_literal_division_replays_strictly(tmp_path):
    theorem = logos.Theorem(Eq(Div(Lit(-7), Lit(2)), Lit(-4)), name="floor_negative")
    logos.check(theorem.proof(lambda goal: Refl(Lit(-4))))
    artifact = tmp_path / "floor.logos"
    logos.export_proof(theorem, artifact)
    result = subprocess.run(
        [CHECKER, "check", "--strict", str(artifact)],
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, result.stderr
    assert "Verified with 0 custom axioms" in result.stdout


@requires_checker
def test_a_literal_divisor_of_zero_is_refused():
    theorem = logos.Theorem(Eq(Div(Lit(1), Lit(0)), Lit(0)), name="literal_zero")
    with pytest.raises(logos.LogosProofError, match="integer division by zero"):
        logos.check(theorem.proof(lambda goal: Refl(Lit(0))))
