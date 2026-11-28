#!/usr/bin/env python3
"""Explain, export or replay the reachability chapter's witnesses."""
from argparse import ArgumentParser
from pathlib import Path

from graph_reachability import ISLAND, START, example_graph, goal_answer, island_answer


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--explain", action="store_true")
    mode.add_argument("--mutate", action="store_true")
    mode.add_argument("--export-reachable", type=Path, metavar="FILE")
    mode.add_argument("--export-unreachable", type=Path, metavar="FILE")
    mode.add_argument("--verify-reachable", type=Path, metavar="FILE")
    mode.add_argument("--verify-unreachable", type=Path, metavar="FILE")
    args = parser.parse_args()

    graph = example_graph(route_to_island=args.mutate)
    goal = goal_answer(graph)
    island = island_answer(graph)

    if args.explain or args.mutate:
        print("goal:", " -> ".join(goal.path.vertices))
        if island.path is None:
            print("island: no path; separator", sorted(island.separator))
        else:
            print("island:", " -> ".join(island.path.vertices))
        return

    if args.export_reachable:
        receipt = graph.export(goal, args.export_reachable)
        print(f"Exported reachable answer to {args.export_reachable} (SHA-256 {receipt.artifact_sha256})")
    elif args.verify_reachable:
        receipt = graph.verify(goal, args.verify_reachable)
        print(f"Verified reachable answer (SHA-256 {receipt.artifact_sha256})")
    elif args.export_unreachable:
        receipt = graph.export(island, args.export_unreachable)
        print(f"Exported unreachable answer to {args.export_unreachable} (SHA-256 {receipt.artifact_sha256})")
    elif args.verify_unreachable:
        receipt = graph.verify(island, args.verify_unreachable)
        print(f"Verified unreachable answer (SHA-256 {receipt.artifact_sha256})")
    else:
        parser.error(f"{ISLAND!r} is only a target; start at {START!r}")


if __name__ == "__main__":
    main()
