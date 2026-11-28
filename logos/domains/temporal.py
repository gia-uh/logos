"""Finite-trace temporal claims over explicit, named transition tables."""
from __future__ import annotations

from collections.abc import Callable, Iterable, Iterator, Mapping
from dataclasses import astuple, dataclass
from hashlib import sha256
import json
from pathlib import Path
from types import MappingProxyType

from logos.expr import And, Eq, Expr, Lit, Not, Or
from logos.kernel import ProofTerm, Refl
from logos.portable import LogosProofError, ProofReceipt, artifact_bytes, verify_artifact

from ._finite import _derive, _truth, budget
from .transition_systems import FiniteTransitionSystem, State, _conjunction


@dataclass(frozen=True)
class Formula:
    """Construct an AP or a Boolean or temporal formula from its operator and operands."""

    op: str
    args: tuple[str | Formula, ...]

    def __post_init__(self):
        arity = {
            "ap": 1, "not": 1, "and": 2, "or": 2, "next": 1, "weak_next": 1,
            "always": 1, "eventually": 1, "until": 2,
        }
        if self.op not in arity or not isinstance(self.args, tuple) or len(self.args) != arity[self.op]:
            raise ValueError("invalid temporal operator or arity")
        if self.op == "ap":
            if not isinstance(self.args[0], str) or not self.args[0]:
                raise ValueError("an atomic proposition requires a nonempty name")
        elif not all(isinstance(child, Formula) for child in self.args):
            raise ValueError("temporal and Boolean operands must be formulas")


@dataclass(frozen=True)
class Trace:
    """An initial state followed by zero or more named transitions and targets."""

    start: State
    steps: tuple[tuple[str, State], ...] = ()

    def __post_init__(self):
        if not isinstance(self.steps, tuple) or any(
            not isinstance(step, tuple) or len(step) != 2 or not isinstance(step[0], str)
            for step in self.steps
        ):
            raise ValueError("trace steps must be a tuple of (name, target) pairs")


class TemporalCounterexample(LogosProofError):
    """A legal prefix whose formula is false under a proposed universal claim."""

    def __init__(self, trace: Trace):
        self.trace = trace
        super().__init__(f"formula fails on legal prefix {trace!r}")


@dataclass(frozen=True, init=False)
class TemporalModel:
    """Pair a transition system with true-state sets for each atomic proposition."""

    system: FiniteTransitionSystem
    atoms: Mapping[str, frozenset[State]]

    def __init__(self, system: FiniteTransitionSystem, atoms: Mapping[str, Iterable[State]]):
        valuation = {name: frozenset(states) for name, states in atoms.items()}
        universe = frozenset(system.universe)
        for name, states in valuation.items():
            if not isinstance(name, str) or not name:
                raise ValueError("atomic proposition names must be nonempty strings")
            if not states <= universe:
                raise ValueError(f"valuation for {name!r} contains a state outside the universe")
        object.__setattr__(self, "system", system)
        object.__setattr__(self, "atoms", MappingProxyType(valuation))

    def evaluate(self, formula: Formula, trace: Trace) -> bool:
        """Evaluate at the first position of a nonempty legal trace."""
        self._validate(formula)
        return _truth(self._lower(formula, self._states(trace), 0, lambda: None), {}) is True

    def export_claim(
        self, formula: Formula, bound: int, path: str | Path, *,
        trace: Trace | None = None, expect: bool = True, timeout: float | None = None,
    ) -> ProofReceipt:
        """Prove and write an exact claim only after strict Rust verification."""
        statement, proof = self._certificate(formula, bound, trace, expect, timeout, prove=True)
        receipt = verify_artifact(artifact_bytes("finite_temporal", statement, (), proof), strict=True)
        Path(path).write_bytes(receipt.artifact)
        return receipt

    def verify_claim(
        self, formula: Formula, bound: int, path: str | Path, *,
        trace: Trace | None = None, expect: bool = True, timeout: float | None = None,
    ) -> ProofReceipt:
        """Rebuild the exact target from the declaration and strictly replay its proof."""
        statement, _ = self._certificate(formula, bound, trace, expect, timeout, prove=False)
        expected = json.loads(artifact_bytes("finite_temporal", statement, (), Refl(Lit(0))))
        artifact = Path(path).read_bytes()
        try:
            bundle = json.loads(artifact)
        except (ValueError, UnicodeError) as error:
            raise LogosProofError("invalid temporal certificate") from error
        if not isinstance(bundle, dict) or bundle.get("target") != expected["target"]:
            raise LogosProofError("certificate statement does not match the temporal claim")
        if bundle.get("custom_axioms") != []:
            raise LogosProofError("temporal certificates require zero custom axioms")
        return verify_artifact(artifact, strict=True)

    def _validate(self, formula: Formula) -> None:
        if not isinstance(formula, Formula):
            raise ValueError("expected a temporal Formula")
        if formula.op == "ap":
            if formula.args[0] not in self.atoms:
                raise ValueError(f"undeclared atomic proposition {formula.args[0]!r}")
        else:
            for child in formula.args:
                self._validate(child)

    def _states(self, trace: Trace) -> tuple[State, ...]:
        if not isinstance(trace, Trace) or trace.start not in self.system.initial:
            raise ValueError("a trace must start at a declared initial state")
        states = [trace.start]
        for number, (name, target) in enumerate(trace.steps, 1):
            if (states[-1], target) not in self.system.transitions.get(name, ()):
                raise ValueError(f"illegal named transition at step {number}")
            states.append(target)
        return tuple(states)

    def _prefixes(self, bound: int) -> Iterator[tuple[Trace, tuple[State, ...]]]:
        indices = {state: i for i, state in enumerate(self.system.universe)}
        outgoing = {state: [] for state in indices}
        for name, edges in sorted(self.system.transitions.items()):
            for source, target in sorted(edges, key=lambda edge: indices[edge[1]]):
                outgoing[source].append((name, target))
        stack = [
            (Trace(state), (state,)) for state in reversed(self.system.universe)
            if state in self.system.initial
        ]
        while stack:
            trace, states = stack.pop()
            yield trace, states
            if len(trace.steps) < bound:
                for name, target in reversed(outgoing[states[-1]]):
                    stack.append((Trace(trace.start, trace.steps + ((name, target),)), states + (target,)))

    def _lower(
        self, formula: Formula, states: tuple[State, ...], index: int,
        check_budget: Callable[[], None],
    ) -> Expr:
        check_budget()
        op, args = formula.op, formula.args
        false = Lit(False)
        true = Not(false)
        last = index == len(states) - 1

        def lower(child: Formula, position: int = index) -> Expr:
            return self._lower(child, states, position, check_budget)

        match op:
            case "ap":
                return true if states[index] in self.atoms[args[0]] else false
            case "not":
                return Not(lower(args[0]))
            case "and":
                return And(lower(args[0]), lower(args[1]))
            case "or":
                return Or(lower(args[0]), lower(args[1]))
            case "next" | "weak_next":
                if last:
                    return true if op == "weak_next" else false
                return lower(args[0], index + 1)
            case "always" | "eventually":
                here = lower(args[0])
                if last:
                    return here
                combine = And if op == "always" else Or
                return combine(here, lower(formula, index + 1))
            case "until":
                right = lower(args[1])
                if last:
                    return right
                return Or(right, And(lower(args[0]), lower(formula, index + 1)))
        raise AssertionError("expected a validated temporal operator")

    def _certificate(
        self, formula: Formula, bound: int, trace: Trace | None, expect: bool,
        timeout: float | None, *, prove: bool,
    ) -> tuple[Expr, ProofTerm]:
        check_budget = budget(timeout)
        check_budget()
        if type(bound) is not int or bound < 0:
            raise ValueError("the transition bound must be a nonnegative integer")
        if type(expect) is not bool or (trace is None and not expect):
            raise ValueError("only a recorded trace can claim a false formula")
        if not self.system.initial:
            raise ValueError("a temporal claim requires at least one initial state")
        self._validate(formula)
        if trace is None:
            executions = self._prefixes(bound)
        else:
            positions = self._states(trace)
            if len(trace.steps) > bound:
                raise ValueError("the recorded trace exceeds the transition bound")
            executions = iter(((trace, positions),))

        states = self.system.universe
        indices = {state: i for i, state in enumerate(states)}
        manifest = [
            "finite-temporal-v1",
            states,
            [state in self.system.initial for state in states],
            {name: sorted((indices[a], indices[b]) for a, b in edges)
             for name, edges in self.system.transitions.items()},
            [state in self.system.safe_states for state in states],
            {name: sorted(indices[state] for state in values) for name, values in self.atoms.items()},
            astuple(formula),
            bound,
            ["all-prefixes-through-bound"] if trace is None else ["recorded", astuple(trace), expect],
        ]
        encoded = json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode("ascii")
        stamp = Lit(int.from_bytes(sha256(encoded).digest(), "big"))
        rows: list[tuple[Expr, ProofTerm]] = [(Eq(stamp, stamp), Refl(stamp))]
        for execution, positions in executions:
            goal = self._lower(formula, positions, 0, check_budget)
            if not expect:
                goal = Not(goal)
            proof = Refl(Lit(0))  # During replay only the target is reconstructed.
            if prove:
                if _truth(goal, {}) is not True:
                    if trace is None:
                        raise TemporalCounterexample(execution)
                    raise LogosProofError("recorded trace has the opposite truth value")
                proof = _derive(goal, {}, {}, "temporal_")
            rows.append((goal, proof))
        result = _conjunction(rows)
        check_budget()
        return result
