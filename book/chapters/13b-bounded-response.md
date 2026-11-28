---
theme: book
title: Will the Request Be Acknowledged?
stem: bounded-response
---

# Will the Request Be Acknowledged?

A client has just issued a request. In the next step the server can
acknowledge it or wait. If the server waits, it acknowledges on the
following step. Choose which observations should count as failures of
“acknowledge within two steps.”

1. The recording ends at the request.
2. The recording ends one step later, with the server still waiting.
3. The recording ends two steps later, with no acknowledgement.

**Prerequisites.** The explicit states and named edges of the two-client lock.

**Outcomes.** Choose a formula for a response deadline, prove it for every
legal prefix through that deadline, and check a recorded counterexample.

## Stop the trace at a position

A legal trace has at least one state, starts in a declared initial state,
and follows a declared edge with its transition name at each step. A start
state alone is a trace with zero transitions. Empty traces are outside the
semantics and are rejected. A trace can end at any state, including one
with outgoing edges. Each atomic proposition has a table of states where
it holds. The same state has the same valuation at every occurrence.

Evaluate a formula at position zero by default. At position $i$, the
operators have these meanings.

| Formula | Finite-trace meaning at $i$ |
| --- | --- |
| Strong next $X p$ | A position $i+1$ exists and $p$ holds there. At the last position this is false. |
| Weak next $X_w p$ | $p$ holds at $i+1$ if that position exists. At the last position this is true. |
| Always $G p$ | $p$ holds at every position from $i$ through the last position, including $i$. |
| Eventually $F p$ | $p$ holds at some position from $i$ through the last position, including $i$. |
| Strong until $p\,U\,q$ | Some position $j\ge i$ in the trace satisfies $q$, and every position from $i$ up to but excluding $j$ satisfies $p$. |

At the last position, always and eventually reduce to their operand,
and strong until reduces to its right operand. If $q$ already holds,
until needs no intervening $p$. Booleans have their usual truth tables.

## Pick the deadline and the quantifier

We require an initial request on **every** legal prefix of at most two
transitions. If the prefix reaches two transitions, we also require
an acknowledgement at position one or two. Write this as
$request\land(\neg X X\top\lor X F\,ack)$.
The initial request is a conjunct, so a model with no initial request
fails even at bound zero. A complete trace is checked separately below
to witness that the response condition is exercised.

An observation that stops short of the deadline has no response
obligation. A deadlock before the deadline follows the same rule. A
deadlock at the deadline is checked for acknowledgement. There is no
implicit stuttering or extension at a deadlock. The example table has
two complete runs through the deadline and no early deadlock. A model
with only early deadlocks can satisfy the guarded formula without
meeting a deadline on any execution. Establishing progress to a
deadline needs an additional claim. The guard is part of the formula:
changing the enumeration bound does not rewrite it.

`Formula(op, args)` takes a tuple of operands. Use `ap` with a name,
`not`, `and`, `or`, `next`, `weak_next`, `always`, `eventually` and
`until` with formula operands. Snapshot both the transition table and
the atomic propositions in a `TemporalModel`.

```python {run}
from pathlib import Path

from logos.domains.temporal import Formula, TemporalCounterexample, TemporalModel, Trace
from logos.domains.transition_systems import FiniteTransitionSystem


def protocol(*, missing_ack=False):
    system = FiniteTransitionSystem(
        ("request", "waiting", "ack", "missed"),
        ("request",),
        {
            "tick": [("request", "ack"), ("request", "waiting")],
            "finish": [("waiting", "missed" if missing_ack else "ack")],
            "stay": [("ack", "ack"), ("missed", "missed")],
        },
        lambda state: True,
    )
    return TemporalModel(system, {"request": {"request"}, "ack": {"ack"}})


request = Formula("ap", ("request",))
ack = Formula("ap", ("ack",))
# Use request OR its negation as the true operand of two strong nexts.
truth = Formula("or", (request, Formula("not", (request,))))
horizon = Formula("next", (Formula("next", (truth,)),))
response = Formula("next", (Formula("eventually", (ack,)),))
claim = Formula("and", (request, Formula("or", (Formula("not", (horizon,)), response))))
complete = Trace("request", (("tick", "waiting"), ("finish", "ack")))
failure = Trace("request", (("tick", "waiting"), ("finish", "missed")))
```

The third observation is the deadline failure. Replay the short
observations with the healthy model, and then check the universal claim
and the recorded complete trace. A recorded claim fixes the start and
the ordered named edges. Its bound is a maximum length in transitions.
Omitting the trace quantifies over every legal prefix through the
bound, including one zero-step trace per initial state. A system
without initial states is rejected for either claim.

```python {run continue}
good = protocol()
assert good.evaluate(claim, Trace("request"))
assert good.evaluate(claim, Trace("request", (("tick", "waiting"),)))

for name, options in (
    ("all-prefixes", {}),
    ("complete-trace", {"trace": complete}),
):
    path = Path(f"{name}.logos")
    good.export_claim(claim, 2, path, **options)
    good.verify_claim(claim, 2, path, **options)
    print(f"{name}: strict proof verified")
```

Python expands the finite formula into a core proposition for each legal
prefix, or just the declared trace. An atomic table entry becomes false
or its negation. Strong until at an intermediate position becomes
“right now, or left now and until at the next position.” These core
propositions form the target together with a SHA-256 fingerprint of the
ordered universe, initial and safety tables, named edges, AP valuation,
formula, bound, quantifier, and the path and polarity for a recorded
claim. `verify_claim` reconstructs that target from the declaration.
The unchanged Rust checker verifies the supplied core proof in strict
mode with zero custom axioms. Python supplies the table, enumeration and
translation. Running Rust by itself checks the core target in the file.
Replay against the declaration additionally checks that this is the
target you asked for. Incomplete search, invalid traces and failed
proof checks cannot create a certificate for a new claim.

## When a step fails

Change the waiting branch to end in `missed`. The failing observation
uses two named edges that really exist in the mutant. You can replay
its negative result independently of the universal search by supplying
the recorded trace and `expect=False`.

```python {run continue}
mutant = protocol(missing_ack=True)
assert not mutant.evaluate(claim, failure)
bad = Path("missing-ack.logos")
mutant.export_claim(claim, 2, bad, trace=failure, expect=False)
mutant.verify_claim(claim, 2, bad, trace=failure, expect=False)
print("Recorded missing acknowledgement verified")

try:
    mutant.export_claim(claim, 2, Path("invalid-mutant.logos"))
except TemporalCounterexample as error:
    assert error.trace == failure
    print("Universal claim fails on the waiting branch")
else:
    raise AssertionError("the missing acknowledgement should fail")
```

Run the [standalone example](https://github.com/gia-uh/logos/blob/main/examples/request_ack.py)
with the Logos wheel installed and the Rust `logos` checker on PATH.
The second command reconstructs the three declarations in a fresh Python
process. The last three commands check the saved artifacts directly.

```bash
# Export and independently replay the three temporal claims
python -I examples/request_ack.py export evidence &&
python -I examples/request_ack.py replay evidence &&
logos check --strict evidence/all-prefixes.logos &&
logos check --strict evidence/complete-trace.logos &&
logos check --strict evidence/missing-ack.logos
```

The example checks one initial request and a fixed horizon in the
declared table. Eventual response to every request on every infinite
execution needs a separate argument about arbitrary request positions
and unbounded progress, with scheduling assumptions if the model needs
them.

## Exit exercise

Stop at `waiting` after the first `tick`. There is an enabled
`finish` edge, but it is outside this trace. Choose the truth values of
strong next acknowledgement, weak next acknowledgement, and “wait for
acknowledgement” expressed as `not ack until ack`. Replace the
three entries with Booleans, then run this block and call
`check_predictions(predictions)`. Each prediction has to match strict
evidence for the same recorded trace.

```python {run continue}
short = Trace("request", (("tick", "waiting"),))
at_wait = (
    Formula("next", (ack,)),
    Formula("weak_next", (ack,)),
    Formula("until", (Formula("not", (ack,)), ack)),
)
def check_predictions(predictions):
    for index, (formula, expected) in enumerate(zip(at_wait, predictions, strict=True)):
        at_last = Formula("next", (formula,))
        path = Path(f"boundary-{index}.logos")
        good.export_claim(at_last, 1, path, trace=short, expect=expected)
        good.verify_claim(at_last, 1, path, trace=short, expect=expected)

predictions = (None, None, None)
```

## Instructor solution

At the last position, there is no next position, and ack has never held.
Weak next is true. Strong next and strong until are false.

```python {run continue}
predictions = (False, True, False)
check_predictions(predictions)
print("Boundary predictions verified:", predictions)
```
