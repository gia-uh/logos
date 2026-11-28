"""Source-derived obligations for the legacy declarative Python fragment.

The VC algorithm comes from logos.proofs at the foundation-v1 base. A
foundation checker receives individual theorem certificates. The connection
between those theorems and execution of the Python program is external.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from hashlib import sha256
import inspect
import json
from pathlib import Path
from types import MappingProxyType
from typing import Callable, Mapping

from logos.contracts import LogosContractError, ProgramTheorem, _same_code
from logos.declarative import _is_trivial
from logos.expr import App, Eq, Expr, ForallNode, Implies
from logos.programs import Program
from logos.proofs import verification_conditions

from .programs_safety import _execution_conditions
from .receipts import _CheckedObligation, _ObligationEvidence, _check_regenerated_claim


@dataclass(frozen=True)
class _ProgramObligations:
    name: str
    source_ref: str
    contract: Expr
    conditions: Mapping[str, Expr]


@dataclass(frozen=True)
class _ProgramReceipt:
    """A source association backed by individually checked obligations."""

    source_ref: str
    obligations: tuple[_CheckedObligation, ...]


def _contract(program: Program) -> Expr:
    """Keep the result equality as an antecedent, including for True (#106)."""
    params = [parameter.var for parameter in program.params]
    result = program.result.var
    call = App(program.function.name, params, program.function)
    statement = Implies(Eq(result, call), program.ensures)
    if not _is_trivial(program.requires):
        statement = Implies(program.requires, statement)
    for var in reversed([*params, result]):
        statement = ForallNode(var, statement)
    return statement


def _conditions(program: Program) -> Mapping[str, Expr]:
    original = verification_conditions(program)
    return MappingProxyType({**original, **_execution_conditions(program, original)})


def _source_reference(function: Callable, name: str, digest: str) -> str:
    module = function.__module__.encode()
    bound_digest = sha256(module + b"\0" + digest.encode()).hexdigest()
    return f"python:{name}:{bound_digest}"


def _source_obligations(function: Callable | ProgramTheorem) -> tuple[_ProgramObligations, ...]:
    """Revalidate the source and regenerate its closed VCs, callees first."""
    if isinstance(function, ProgramTheorem):
        function._revalidate()
        source = inspect.getsource(function.about).encode()
        digest = sha256(source + b"\0" + repr(function.statement).encode()).hexdigest()
        source_ref = _source_reference(function.about, function.name, digest)
        return (_ProgramObligations(
            function.name, source_ref, function.statement, _conditions(function.program),
        ),)

    root = getattr(function, "__logos_function__", None)
    if root is None or root.fn is not function:
        raise TypeError("expected a source-bound program declaration or loop theorem")
    root.revalidate()
    plans = {}

    def visit(declaration):
        if id(declaration) in plans:
            return
        bindings = [(declaration.fn, declaration.translation.code)]
        bindings.extend((clause.function, clause.code) for clause in declaration.clauses())
        for bound, code in bindings:
            if not _same_code(bound.__code__, code):
                raise LogosContractError(f"{bound.__name__!r} has a different live code object")
        for call in declaration.translation.calls:
            visit(call.callee)
        program = declaration.rebuild()
        source_ref = _source_reference(declaration.fn, program.name, declaration.fingerprint())
        plans[id(declaration)] = _ProgramObligations(
            program.name, source_ref, _contract(program),
            _conditions(program),
        )

    visit(root)
    return tuple(plans.values())


def _check_program(
    function: Callable | ProgramTheorem,
    elaborate: Callable[[str, Expr, str], _ObligationEvidence] | None = None,
    *,
    checker: Path,
    cwd: Path,
    candidates: Mapping[tuple[str, str], bytes] | None = None,
) -> tuple[_ProgramReceipt, ...]:
    """Check all VCs for a source program and its transitive callees.

    The frontend elaborates each regenerated goal in a fresh environment.
    If a candidate is supplied, it must have the same target, declarations,
    and association, with only the selected proof body open to replacement.
    """
    if elaborate is None:
        from .programs_translation import _elaborate_program_obligation

        elaborate = _elaborate_program_obligation
    plans = _source_obligations(function)
    if candidates is not None:
        keys = {(plan.source_ref, name) for plan in plans for name in plan.conditions}
        if set(candidates) != keys:
            raise ValueError("candidate evidence does not cover exactly the regenerated programs and VCs")

    def check(plan, name, goal):
        expected = elaborate(name, goal, plan.source_ref)
        supplied = expected.artifact if candidates is None else candidates[plan.source_ref, name]
        checked = _check_regenerated_claim(expected.artifact, supplied, checker=checker, cwd=cwd)
        if json.loads(checked.judgment_json)["unverified_program_ref"] != plan.source_ref:
            raise ValueError(f"{name}: checker judgment differs from regenerated source binding")
        return replace(checked, name=name)

    receipts = tuple(
        _ProgramReceipt(
            plan.source_ref,
            tuple(check(plan, name, goal) for name, goal in plan.conditions.items()),
        )
        for plan in plans
    )
    fresh = _source_obligations(function)
    if [plan.source_ref for plan in plans] != [plan.source_ref for plan in fresh]:
        raise ValueError("source binding changed during replay")
    return receipts
