import json
import shutil
import subprocess

import pytest

from logos.foundation_v2 import wire

from logos import LogosProofError
from logos.domains.temporal import Formula, TemporalCounterexample, TemporalModel, Trace
from logos.domains.transition_systems import FiniteTransitionSystem


def f(op, *args):
    return Formula(op, args)


P, Q = f("ap", "p"), f("ap", "q")
START = Trace("start")
WAIT = Trace("start", (("tick", "wait"),))
ACK = Trace("start", (("tick", "wait"), ("finish", "ack")))
FAST = Trace("start", (("tick", "ack"),))
FAIL = Trace("start", (("tick", "wait"), ("finish", "missed")))
TRUE = f("or", P, f("not", P))
CLAIM = f("and", P, f("or", f("not", f("next", f("next", TRUE))), f("next", f("eventually", Q))))


def model(*, finish="ack", initial=("start",), p=("start", "wait"), extra=()):
    transitions = {"tick": (("start", "ack"), ("start", "wait"), *extra)}
    if finish is not None:
        transitions["finish"] = (("wait", finish),)
    return TemporalModel(
        FiniteTransitionSystem(("start", "wait", "ack", "missed"), initial, transitions, lambda _: True),
        {"p": p, "q": ("ack",)},
    )


@pytest.mark.parametrize(("formula", "trace", "expected"), [
    (f("next", P), START, False),
    (f("weak_next", Q), START, True),
    (f("next", Q), FAST, True),
    (f("weak_next", Q), WAIT, False),
    (f("always", P), WAIT, True),
    (f("always", P), ACK, False),
    (f("eventually", P), START, True),
    (f("eventually", Q), WAIT, False),
    (f("eventually", Q), ACK, True),
    (f("until", P, Q), WAIT, False),
    (f("until", P, Q), ACK, True),
    (f("until", f("not", P), Q), ACK, False),
    (f("next", f("until", P, Q)), FAST, True),
])
def test_finite_semantics(formula, trace, expected):
    assert model().evaluate(formula, trace) is expected


def test_illegal_empty_and_unknown_trace_input(tmp_path):
    for trace in (None, Trace("wait"), Trace("unknown"), Trace("start", (("finish", "ack"),)),
                  Trace("start", (("tick", "missed"),))):
        with pytest.raises(ValueError):
            model().evaluate(Q, trace)
    with pytest.raises(ValueError, match="undeclared"):
        model().evaluate(f("next", f("ap", "unknown")), START)
    with pytest.raises(ValueError, match="at least one initial state"):
        model(initial=()).export_claim(CLAIM, 0, tmp_path / "empty.logos")
    with pytest.raises(ValueError, match="exceeds"):
        model().export_claim(CLAIM, 1, tmp_path / "too-long.logos", trace=ACK)
    assert not list(tmp_path.iterdir())


def test_universal_prefixes_include_zero_and_every_initial_and_branch(tmp_path):
    path = tmp_path / "rejected.logos"
    with pytest.raises(TemporalCounterexample) as zero:
        model().export_claim(f("next", TRUE), 2, path)
    assert zero.value.trace == START
    with pytest.raises(TemporalCounterexample) as other_initial:
        model(initial=("start", "missed")).export_claim(P, 0, path)
    assert other_initial.value.trace == Trace("missed")
    with pytest.raises(TemporalCounterexample) as branch:
        model(finish="missed").export_claim(CLAIM, 2, path)
    assert branch.value.trace == FAIL
    with pytest.raises(TemporalCounterexample) as named_successor:
        model(extra=(("start", "missed"),)).export_claim(f("weak_next", f("or", P, Q)), 1, path)
    assert named_successor.value.trace == Trace("start", (("tick", "missed"),))
    with pytest.raises(TimeoutError):
        model().export_claim(CLAIM, 2, path, timeout=0)
    assert not path.exists()


requires_checker = pytest.mark.skipif(shutil.which("logos") is None, reason="requires Rust logos")


@requires_checker
def test_strict_recorded_and_universal_evidence(tmp_path):
    good = model()
    mutant = model(finish="missed")
    cases = [
        (good, P, 0, {}),
        (good, CLAIM, 2, {}),
        (good, f("until", P, Q), 2, {"trace": ACK}),
        (mutant, CLAIM, 2, {"trace": FAIL, "expect": False}),
        (model(finish=None), CLAIM, 2, {}),
        (model(finish=None), CLAIM, 1, {"trace": WAIT}),
    ]
    for index, (declaration, formula, bound, options) in enumerate(cases):
        path = tmp_path / f"claim-{index}.logos"
        receipt = declaration.export_claim(formula, bound, path, **options)
        assert declaration.verify_claim(formula, bound, path, **options) == receipt
        result = subprocess.run(
            ["logos", "check", "--strict", "--json", str(path)], check=True, capture_output=True,
        )
        assert json.loads(result.stdout)["assumptions"] == []
    with pytest.raises(ValueError, match="illegal"):
        good.verify_claim(CLAIM, 2, tmp_path / "claim-3.logos", trace=FAIL, expect=False)


@requires_checker
def test_exact_replay_rejects_changed_declarations_and_tampering(tmp_path):
    good = model()
    path = tmp_path / "recorded.logos"
    good.export_claim(CLAIM, 2, path, trace=ACK)
    for declaration, formula, bound, options in (
        (model(extra=(("start", "missed"),)), CLAIM, 2, {"trace": ACK}),
        (model(p=("start",)), CLAIM, 2, {"trace": ACK}),
        (good, f("and", CLAIM, TRUE), 2, {"trace": ACK}),
        (good, CLAIM, 3, {"trace": ACK}),
        (good, CLAIM, 2, {"trace": FAST}),
        (good, CLAIM, 2, {"trace": ACK, "expect": False}),
        (good, CLAIM, 2, {}),
    ):
        with pytest.raises(LogosProofError, match="does not match"):
            declaration.verify_claim(formula, bound, path, **options)
    original = path.read_bytes()
    bundle = json.loads(original)
    bundle["declarations"].append(wire.postulate("untrusted", wire.global_("Int"), "test mutation"))
    path.write_text(json.dumps(bundle))
    with pytest.raises(LogosProofError, match="zero custom axioms"):
        good.verify_claim(CLAIM, 2, path, trace=ACK)
    bundle = json.loads(original)
    target = next(item for item in bundle["declarations"] if item["id"] == bundle["target"])
    target["body"] = {"tampered": True}
    path.write_text(json.dumps(bundle))
    with pytest.raises(LogosProofError, match="Rust logos check failed"):
        good.verify_claim(CLAIM, 2, path, trace=ACK)
    path.write_bytes(b"{")
    with pytest.raises(LogosProofError, match="invalid temporal certificate"):
        good.verify_claim(CLAIM, 2, path, trace=ACK)
