"""Re-evaluate PRs from the checked-out main policy without running head code."""
import argparse
import json
import os
import subprocess
import sys

from freeze import check, git

CONTEXT = "logos/trusted-foundation-freeze"


def github(*args):
    return subprocess.check_output(["gh", "api", *args])


def status(repo, head, state):
    github(f"repos/{repo}/statuses/{head}", "-f", f"state={state}",
           "-f", f"context={CONTEXT}", "--silent")


def live_pull(repo, number):
    return json.loads(github(f"repos/{repo}/pulls/{number}"))


def reconcile(repo, main, number):
    pull = live_pull(repo, number)
    if pull["state"] != "open" or pull["base"]["ref"] != "main":
        raise ValueError("PR must be open and target main")
    base, head = pull["base"]["sha"], pull["head"]["sha"]
    accepted = False
    try:
        if base != main:
            raise ValueError("the policy checkout must match the current PR base")
        git("fetch", "--no-tags", "--depth=1", "origin", f"refs/pull/{number}/head")
        if git("rev-parse", "FETCH_HEAD").decode().strip() != head:
            raise ValueError("proposal changed during fetch")
        os.environ["FOUNDATION_PR"] = str(number)
        counts = check(base, head)
        live = live_pull(repo, number)
        if live["state"] != "open" or live["head"]["sha"] != head or live["base"]["sha"] != base:
            raise ValueError("proposal changed during evaluation")
        accepted = True
        print(f"PR {number} at {head}: {counts[0]} changed paths, {counts[1]} protected paths")
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as error:
        print(f"PR {number} at {head}: freeze gate denied: {error}", file=sys.stderr)
    finally:
        verdict = "success" if accepted else "failure"
        try:
            current = json.loads(github(f"repos/{repo}/commits/{head}/status"))
            already_reported = any(
                item["context"] == CONTEXT and item["state"] == verdict
                for item in current["statuses"]
            )
        except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError):
            status(repo, head, "failure")
            raise
        if not already_reported:
            status(repo, head, verdict)
    return accepted


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--pr", type=int)
    args = parser.parse_args()
    repo = os.environ["GITHUB_REPOSITORY"]
    base = git("rev-parse", "HEAD").decode().strip()
    if args.pr is not None:
        return 0 if reconcile(repo, base, args.pr) else 1
    pages = json.loads(github("--paginate", "--slurp", f"repos/{repo}/pulls?state=open&base=main"))
    total = 0
    for page in pages:
        for pull in page:
            reconcile(repo, base, pull["number"])
            total += 1
    print(f"Processed {total} open proposals")
    return 0


if __name__ == "__main__":
    sys.exit(main())
