"""Export or replay bounded response and a recorded missing-ack counterexample."""
import argparse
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("export", "replay"))
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    good, mutant = protocol(), protocol(missing_ack=True)
    if args.mode == "export":
        args.directory.mkdir(parents=True, exist_ok=True)
    for model, name, options in (
        (good, "all-prefixes", {}),
        (good, "complete-trace", {"trace": complete}),
        (mutant, "missing-ack", {"trace": failure, "expect": False}),
    ):
        operation = model.export_claim if args.mode == "export" else model.verify_claim
        operation(claim, 2, args.directory / f"{name}.logos", **options)
        print(f"{name}: strict proof verified")
    if args.mode == "export":
        try:
            mutant.export_claim(claim, 2, args.directory / "invalid-mutant.logos")
        except TemporalCounterexample as error:
            if error.trace != failure:
                raise
            print(f"Mutant universal claim failed on {error.trace.steps}")
        else:
            raise AssertionError("the mutant must fail the universal claim")


if __name__ == "__main__":
    main()
