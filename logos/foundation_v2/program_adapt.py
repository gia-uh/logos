"""Replay the archived punycode ``adapt`` theorem against canonical source.

The frozen row-63 archive contains the exact target, contract, declared
environment and program body of the production-contract chapter.  This
importer binds that archive to the canonical Python body, regenerates the
source verification conditions through the generic program layer, and checks
the archived evidence for the conditions the archive actually contains.
"""
from __future__ import annotations

from hashlib import sha256
import inspect
import json
from pathlib import Path
from types import SimpleNamespace

from logos.contracts import LogosContractError, _bind_source, _program_theorem
from logos.expr import (
    Add, And, Div, Eq, Forall, Implies, Le, Lit, Lt, Mul, Neg, Not, Or, Sub, Var,
)
from logos.kernel import ProgramRef, Refl
from logos.portable import (
    LogosProofError, ProofReceipt, artifact_bytes, statement_declarations,
)
from logos.programs import ProgramContract
from logos.proofs import ProofSearchError, build_program_obligations

from .programs import _check_program, _source_obligations
from .programs_translation import _elaborate_program_input, _program_obligation_input
from .receipts import _ObligationEvidence, _check_obligation, _check_regenerated_claim
from .receipts_program import _encode_program_receipt


_ARCHIVE = "224b61edc6e420f6b588631ee1bd0d92bfa31692e0b1b3b02056cb6c812adeb8"
_SOURCE = "a633eefc6683a295844ccd45d2eedc5e83948bc009b4abef6e30632a99803064"
_THEOREM = "adapt_bias_nonnegative"
_STRICT_PREMISE = "loop0.exit.strict_premise"


def _decode(node, symbols):
    """Read the archived expression fragment into authoring expressions."""
    tag = node["tag"]
    if tag == "int":
        return Lit(int(node["value"]))
    if tag == "symbol":
        try:
            return symbols[node["id"]]
        except KeyError as error:
            raise ValueError(f"archived expression names unknown symbol {node['id']!r}") from error
    if tag in {"add", "sub", "mul", "div"}:
        return {"add": Add, "sub": Sub, "mul": Mul, "div": Div}[tag](
            _decode(node["left"], symbols), _decode(node["right"], symbols),
        )
    if tag == "neg":
        return Neg(_decode(node["operand"], symbols))
    if tag in {"eq", "le", "lt"}:
        return {"eq": Eq, "le": Le, "lt": Lt}[tag](
            _decode(node["left"], symbols), _decode(node["right"], symbols),
        )
    if tag == "and":
        return And(_decode(node["left"], symbols), _decode(node["right"], symbols))
    if tag == "or":
        return Or(_decode(node["left"], symbols), _decode(node["right"], symbols))
    if tag == "not":
        return Not(_decode(node["operand"], symbols))
    if tag == "implies":
        return Implies(_decode(node["left"], symbols), _decode(node["right"], symbols))
    raise ValueError(f"unsupported archived expression tag {tag!r}")


def _program_shape(program):
    return json.dumps(
        {key: value for key, value in program.items() if key != "obligations"},
        sort_keys=True, separators=(",", ":"),
    )


def _loop(program):
    loops = [statement for statement in program["body"] if statement.get("tag") == "while"]
    if len(loops) != 1:
        raise ValueError("adapt archive must contain exactly one loop")
    return loops[0]


def _prepare(function, archive):
    """Bind the frozen archive to live source and return (theorem, evidence, archive)."""
    raw = archive if isinstance(archive, bytes) else Path(archive).read_bytes()
    if sha256(raw).hexdigest() != _ARCHIVE:
        raise ValueError("adapt archive differs from frozen row 63")
    try:
        original = json.loads(raw)
    except (ValueError, UnicodeError) as error:
        raise ValueError(f"adapt archive is not valid JSON: {error}") from error
    if original.get("format") != "logos-proof-v1" or original.get("theory") != "logos-core-v1":
        raise ValueError("adapt archive is not a legacy core proof")
    if original.get("name") != _THEOREM or original.get("custom_axioms") != []:
        raise ValueError("adapt archive statement name or axioms differ from the frozen row")
    if original.get("proof") != {"tag": "program_ref", "id": "g1"}:
        raise ValueError("adapt archive proof is not program reference g1")
    programs = original.get("programs")
    if not isinstance(programs, list) or len(programs) != 1 or programs[0].get("id") != "g1":
        raise ValueError("adapt archive must contain exactly program g1")

    if getattr(function, "__name__", None) != "adapt":
        raise ValueError("adapt source function must be named adapt")
    source_path = inspect.getsourcefile(function)
    if source_path is None or sha256(Path(source_path).read_bytes()).hexdigest() != _SOURCE:
        raise ValueError("adapt source differs from the frozen canonical example")
    names, variables, fragment = _bind_source(function)
    if fragment.program is None:
        raise ValueError("adapt source is not a single-loop program")

    result = Var("result", int)
    locals_by_name = {item.name: item.var for item in fragment.program.locals}
    ghosts_by_name = {item.name: item.var for item in fragment.program.ghosts}
    symbols = {}
    for entry in original.get("declarations", []):
        name = entry.get("name")
        if name in variables:
            variable = variables[name]
        elif name in locals_by_name:
            variable = locals_by_name[name]
        elif name in ghosts_by_name:
            variable = ghosts_by_name[name]
        elif name == result.name:
            variable = result
        else:
            raise ValueError(f"archived declaration {name!r} has no live source variable")
        symbols[entry["id"]] = variable

    contract = ProgramContract(
        requires=_decode(programs[0]["requires"], symbols),
        ensures=_decode(programs[0]["ensures"], symbols),
        invariant=_decode(_loop(programs[0])["invariant"], symbols),
        variant=_decode(_loop(programs[0])["variant"], symbols),
    )
    theorem = _program_theorem(
        SimpleNamespace(__name__=_THEOREM), function, variables, names, fragment, result, contract,
    )

    live = json.loads(artifact_bytes(
        theorem.name, theorem.statement, statement_declarations(theorem.statement),
        ProgramRef(theorem.program, theorem.statement),
    ))
    if live["target"] != original["target"]:
        raise ValueError("adapt target differs from the archived statement")
    if live["functions"] != original["functions"]:
        raise ValueError("adapt function declaration differs from the archived environment")
    if live["declarations"] != original["declarations"]:
        raise ValueError("adapt typed declarations differ from the archived environment")
    if _program_shape(live["programs"][0]) != _program_shape(programs[0]):
        raise ValueError("adapt body or contract differs from the archived program")

    archived = {}
    for obligation in programs[0].get("obligations", []):
        if obligation["id"] in archived:
            raise ValueError("adapt archive repeats an obligation")
        archived[obligation["id"]] = obligation["proof"]
    expected = set(build_program_obligations(theorem.program))
    if set(archived) != expected:
        missing = sorted(expected - set(archived))
        extra = sorted(set(archived) - expected)
        raise ValueError(f"adapt archived obligations differ: missing={missing} extra={extra}")
    return theorem, archived, original


def _strict_division_step(node):
    """The archived ``div_nonneg`` application with a strict ``0 < divisor`` step."""
    if not (isinstance(node, dict) and node.get("tag") == "implies_elim"):
        return None
    implication = node.get("implication")
    if not (isinstance(implication, dict) and implication.get("tag") == "implies_elim"):
        return None
    law = implication.get("implication")
    if not (isinstance(law, dict) and law.get("tag") == "core_law"
            and law.get("id") == "div_nonneg"):
        return None
    arguments = law.get("args")
    if not (isinstance(arguments, list) and len(arguments) == 2):
        return None
    premise = node.get("premise")
    if not (isinstance(premise, dict) and premise.get("tag") == "linear"):
        return None
    conclusion = premise.get("conclusion")
    if not (isinstance(conclusion, dict) and conclusion.get("tag") == "lt"
            and conclusion.get("left") == {"tag": "int", "value": "0"}
            and conclusion.get("right") == arguments[1]):
        return None
    return node


def _strict_premise(proof):
    """The archived ``0 < delta + 38`` step replaced by the total sign law."""
    step = _strict_division_step(proof)
    return None if step is None else step["premise"]


def _strict_division_steps(node):
    """Every strict ``div_nonneg`` application in ``node``, in traversal order."""
    if isinstance(node, dict):
        found = [node] if _strict_division_step(node) is not None else []
        for value in node.values():
            found.extend(_strict_division_steps(value))
        return found
    if isinstance(node, list):
        return [step for value in node for step in _strict_division_steps(value)]
    return []


def _binder_context(proof, selected):
    """The universal sorts and proof binders enclosing ``selected``.

    A ``forall_intro`` binds in its body.  ``implies_intro`` and ``have`` bind
    only in their body: their premise or proof is checked in the outer scope,
    and the translator follows that same rule.
    """
    sorts = []
    hypotheses = []

    def visit(node):
        if not isinstance(node, dict):
            return False
        if node is selected:
            return True
        tag = node.get("tag")
        if tag == "forall_intro":
            sorts.append(node.get("sort"))
            if visit(node.get("body")):
                return True
            sorts.pop()
            return False
        if tag in {"implies_intro", "have"}:
            for key in ("premise", "proof"):
                if visit(node.get(key)):
                    return True
            hypotheses.append(node.get("binder"))
            if visit(node.get("body")):
                return True
            hypotheses.pop()
            return False
        for value in node.values():
            if isinstance(value, (dict, list)) and visit(value):
                return True
        return False

    if not visit(proof):
        raise ValueError("adapt exit does not scope the strict division step")
    return tuple(sorts), tuple(hypotheses)


def _total_division_replay(proof, archived):
    """The internal opt-in for the one exact archived strict division step.

    Both the packaged (dead-fact-pruned) proof and the archive must contain
    exactly one strict ``div_nonneg`` application, and they must be the same
    node.  The returned token also carries the enclosing binder context so the
    translator refuses the rewrite anywhere else.
    """
    from .program_evidence import _TotalDivisionReplay, _canonical_node

    bundled = _strict_division_steps(proof)
    original = _strict_division_steps(archived)
    if len(bundled) != 1 or len(original) != 1:
        return None
    if _canonical_node(bundled[0]) != _canonical_node(original[0]):
        return None
    sorts, hypotheses = _binder_context(proof, bundled[0])
    return _TotalDivisionReplay(_canonical_node(original[0]), sorts, hypotheses)


def _isolate_strict_premise(proof):
    """Rebuild the archived binder scope around the selected strict step."""
    wrappers = []
    node = proof
    while isinstance(node, dict):
        tag = node.get("tag")
        if tag not in {"forall_intro", "implies_intro", "have"}:
            raise ValueError("adapt exit proof does not open with binders")
        wrappers.append(node)
        child = node.get("body")
        if isinstance(child, dict) and child.get("tag") == "have":
            selected = _strict_premise(child.get("proof"))
            if selected is not None:
                rebuilt = selected
                for wrapper in reversed(wrappers):
                    item = {key: value for key, value in wrapper.items() if key != "body"}
                    item["body"] = rebuilt
                    rebuilt = item
                return rebuilt, selected
        node = child
    raise ValueError("adapt exit proof does not scope the strict premise")


def _decode_archive(node, binders):
    """Read an archived arithmetic fragment against its opening binders."""
    tag = node["tag"]
    if tag == "int":
        return Lit(int(node["value"]))
    if tag == "bound":
        index = node["index"]
        if type(index) is not int or not 0 <= index < len(binders):
            raise ValueError(f"out-of-scope archived binder {index!r}")
        return binders[len(binders) - 1 - index]
    if tag in {"add", "sub", "mul", "div"}:
        return {"add": Add, "sub": Sub, "mul": Mul, "div": Div}[tag](
            _decode_archive(node["left"], binders),
            _decode_archive(node["right"], binders),
        )
    if tag == "neg":
        return Neg(_decode_archive(node["operand"], binders))
    if tag in {"eq", "le", "lt"}:
        return {"eq": Eq, "le": Le, "lt": Lt}[tag](
            _decode_archive(node["left"], binders),
            _decode_archive(node["right"], binders),
        )
    if tag == "and":
        return And(_decode_archive(node["left"], binders),
                   _decode_archive(node["right"], binders))
    if tag == "or":
        return Or(_decode_archive(node["left"], binders),
                  _decode_archive(node["right"], binders))
    if tag == "not":
        return Not(_decode_archive(node["operand"], binders))
    if tag == "implies":
        return Implies(_decode_archive(node["left"], binders),
                       _decode_archive(node["right"], binders))
    raise ValueError(f"unsupported archived expression tag {tag!r}")


def _strict_premise_goal(proof, selected):
    """The closed judgment of the archived strict step under its own binders."""
    binders = []
    node = proof
    while isinstance(node, dict) and node.get("tag") == "forall_intro":
        if node.get("sort") != "int" or not isinstance(node.get("name"), str):
            raise ValueError("adapt exit strict premise is not integer-scoped")
        binders.append(Var(node["name"], int))
        node = node["body"]
    if not (isinstance(node, dict) and node.get("tag") == "implies_intro"):
        raise ValueError("adapt exit strict premise has no contract premise")
    antecedent = _decode_archive(node["premise"], binders)
    consequent = _decode_archive(selected["conclusion"], binders)
    return Forall(*binders, Implies(antecedent, consequent))


def _strict_premise_evidence(theorem, archived):
    """Native evidence for the exact archived ``0 < delta + 38`` step."""
    from .program_evidence import _program_translator

    proof = archived["loop0.exit"]
    isolated, selected = _isolate_strict_premise(proof)
    goal = _strict_premise_goal(proof, selected)
    bundle = json.loads(artifact_bytes(
        _STRICT_PREMISE, goal, statement_declarations(goal), Refl(Lit(0)),
    ))
    bundle["proof"] = isolated
    native = _program_translator().translate(bundle)
    output = json.loads(native)
    selected_declaration = next(
        item for item in output["declarations"] if item["id"] == output["target"]
    )
    return _ObligationEvidence(native, output["target"], selected_declaration["type"])


def _check_strict_premise(theorem, archived, *, checker, cwd):
    """Check the replaced archived step as its own postulate-free certificate."""
    return _check_obligation(
        _STRICT_PREMISE, _strict_premise_evidence(theorem, archived),
        checker=Path(checker), cwd=Path(cwd), source_ref=None,
    )


def _elaborate(name, goal, source_ref, archived):
    """Replay archived evidence for its own condition, or search a new proof."""
    if name not in archived:
        return _elaborate_program_input(
            _program_obligation_input(name, goal), source_ref,
        )
    from .program_evidence import _program_translator, _used_evidence

    bundle = json.loads(artifact_bytes(
        name, goal, statement_declarations(goal), Refl(Lit(0)),
    ))
    # Local facts the replayed body never cites are dead weight in the native
    # artifact; dropping them cannot justify anything the body uses.
    bundle["proof"] = _used_evidence(archived[name])
    total_division = (
        _total_division_replay(bundle["proof"], archived[name])
        if name == "loop0.exit" else None
    )
    native = _program_translator(total_division=total_division).translate(
        bundle, program_ref=source_ref,
    )
    output = json.loads(native)
    selected = next(item for item in output["declarations"] if item["id"] == output["target"])
    return _ObligationEvidence(native, output["target"], selected["type"])


def _audit_adapt(function, archive, *, checker, cwd):
    """Return one row per regenerated source VC, including the first failure."""
    theorem, archived, _ = _prepare(function, archive)
    plan, = _source_obligations(theorem)
    rows = []
    for name, goal in plan.conditions.items():
        try:
            evidence = _elaborate(name, goal, plan.source_ref, archived)
            checked = _check_regenerated_claim(
                evidence.artifact, evidence.artifact, checker=checker, cwd=cwd,
            )
            rows.append((name, "verified", checked.artifact_sha256))
        except (ProofSearchError, LogosProofError, ValueError) as error:
            rows.append((name, f"{type(error).__name__}: {error}", None))
    for index, (name, detail, digest) in enumerate(rows):
        if name == "loop0.exit" and detail == "verified":
            try:
                _check_strict_premise(theorem, archived, checker=checker, cwd=cwd)
            except (LogosProofError, OSError, ValueError) as error:
                rows[index] = (name, f"{type(error).__name__}: {error}", None)
    return rows


def _replay_adapt(function, archive, *, checker, cwd, artifact=None):
    theorem, archived, _ = _prepare(function, archive)
    _check_strict_premise(theorem, archived, checker=checker, cwd=cwd)

    def elaborate(name, goal, source_ref):
        return _elaborate(name, goal, source_ref, archived)

    try:
        programs = _check_program(
            theorem, elaborate=elaborate, checker=checker, cwd=cwd,
        )
    except ProofSearchError:
        raise
    except (LogosContractError, LogosProofError, ValueError) as error:
        raise ValueError(f"could not replay adapt source: {error}") from error
    receipt = _encode_program_receipt(programs)
    if artifact is not None and receipt.artifact != artifact:
        raise ValueError("stored adapt receipt differs from regenerated judgments")
    return receipt
