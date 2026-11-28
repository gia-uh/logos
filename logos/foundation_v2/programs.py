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
from logos.declarative import program_statement
from logos.expr import Expr
from logos.portable import LogosProofError
from logos.programs import Program
from logos.proofs import ProofSearchError, build_program_obligations, prove_condition, verification_conditions

from .programs_safety import _execution_conditions
from .receipts import _CheckedObligation, _ObligationEvidence, _check_regenerated_claim


@dataclass(frozen=True)
class _ProgramObligations:
    name: str
    source_ref: str
    contract: Expr
    conditions: Mapping[str, Expr]
    program: Program


@dataclass(frozen=True)
class _ProgramReceipt:
    """A source association backed by individually checked obligations."""

    source_ref: str
    obligations: tuple[_CheckedObligation, ...]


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
            function.program,
        ),)

    return tuple(
        _ProgramObligations(
            program.name, source_ref, program_statement(program), _conditions(program), program,
        )
        for declaration, source_ref in _source_declarations(function)
        for program in (declaration.rebuild(),)
    )


def _source_declarations(function: Callable):
    root = getattr(function, "__logos_function__", None)
    if root is None or root.fn is not function:
        raise TypeError("expected a source-bound @logos.function")
    root.revalidate()
    ordered = {}

    def visit(declaration):
        if id(declaration) in ordered:
            return
        bindings = [(declaration.fn, declaration.translation.code)]
        bindings.extend((clause.function, clause.code) for clause in declaration.clauses())
        for bound, code in bindings:
            if not _same_code(bound.__code__, code):
                raise LogosContractError(f"{bound.__name__!r} has a different live code object")
        for call in declaration.translation.calls:
            visit(call.callee)
        digest = declaration.fingerprint()
        source_ref = _source_reference(declaration.fn, declaration.name, digest)
        ordered[id(declaration)] = (declaration, source_ref)

    visit(root)
    return tuple(ordered.values())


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
    plans = _source_obligations(function)
    if candidates is not None:
        keys = {(plan.source_ref, name) for plan in plans for name in plan.conditions}
        if set(candidates) != keys:
            raise ValueError("candidate evidence does not cover exactly the regenerated programs and VCs")

    proposals = {}
    if elaborate is None:
        from .programs_translation import _elaborate_program_input, _program_obligation_input

        for plan in plans:
            proofs = build_program_obligations(plan.program)
            for name, goal in plan.conditions.items():
                if name not in proofs:
                    try:
                        proofs[name] = prove_condition(goal)
                    except ProofSearchError as error:
                        raise ProofSearchError(f"{name}: {error}") from error
                proposals[plan.source_ref, name] = _program_obligation_input(name, goal, proofs[name])

    def check(plan, name, goal):
        if elaborate is None:
            try:
                expected = _elaborate_program_input(
                    proposals[plan.source_ref, name], plan.source_ref,
                )
            except (ValueError, LogosProofError) as error:
                # Name the verification condition before the translator's
                # missing-declaration diagnostic, so the first blocker is the
                # actual VC rather than a bare importer error.
                raise ProofSearchError(f"{name}: {error}") from error
        else:
            try:
                expected = elaborate(name, goal, plan.source_ref)
            except (ValueError, LogosProofError) as error:
                raise ProofSearchError(f"{name}: {error}") from error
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
    # Every program in the call chain keeps the obligations just checked, not
    # only the root. The freshness pass rebuilds each program, so attach by
    # source reference after it; otherwise checking a caller leaves a callee's
    # certified program with an empty obligation map.
    by_reference = {receipt.source_ref: receipt for receipt in receipts}
    for plan in fresh:
        receipt = by_reference[plan.source_ref]
        plan.program.obligations = {item.name: item for item in receipt.obligations}
    return receipts
