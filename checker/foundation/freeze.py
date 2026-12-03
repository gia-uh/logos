"""Run from the trusted base tree. Inspect proposed Git objects as data only."""
import json
import os
import re
import subprocess
import sys

# These paths can author candidate proofs. Verification and receipts live in
# the protected bridge or native checker, outside these prefixes.
AUTHORING = (b"logos/domains/", b"logos/tactics/", b"book/examples/", b"examples/")
DOCS = (b"book/", b"docs/")

CONTROLS = (
    b".github/",
    b"checker/foundation/freeze.py",
    b"checker/foundation/reconcile.py",
    b"checker/foundation/freeze_control_test.py",
    b"checker/foundation/freeze-policy.md",
)
EVIDENCE = "checker/foundation/extensions/nonexpressibility.md"


def git(*args):
    return subprocess.check_output(["git", *args])


def changed(base, head):
    return set(git("diff", "--no-renames", "--name-only", "-z", base, head, "--").split(b"\0")) - {b""}


def review_data(repo, pr):
    result = subprocess.check_output(
        ["gh", "api", "--paginate", "--slurp", f"repos/{repo}/pulls/{pr}/reviews"],
    )
    return [item for page in json.loads(result) for item in page]


def authorize(base, head, paths):
    owner = os.environ.get("FOUNDATION_OWNER_ID", "")
    reviewer = os.environ.get("FOUNDATION_REVIEWER_ID", "")
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    pr = os.environ.get("FOUNDATION_PR", "")
    if (
        not all(re.fullmatch(r"[1-9][0-9]*", value) for value in (owner, reviewer, pr))
        or owner == reviewer
        or not re.fullmatch(r"[\w.-]+/[\w.-]+", repo, re.ASCII)
    ):
        raise ValueError("missing distinct trusted owner and independent reviewer configuration")
    if EVIDENCE.encode() not in paths:
        raise ValueError("change must include new nonexpressibility evidence")
    mode, kind, blob = git("ls-tree", head, "--", EVIDENCE).split(b"\t", 1)[0].decode().split()
    if (mode, kind) != ("100644", "blob"):
        raise ValueError("evidence must be an ordinary committed file")
    if git("cat-file", "-s", blob).strip() == b"0":
        raise ValueError("evidence is empty")
    pull = json.loads(subprocess.check_output(["gh", "api", f"repos/{repo}/pulls/{pr}"]))
    if pull["head"]["sha"] != head or pull["base"]["sha"] != base or pull["state"] != "open":
        raise ValueError("authorization does not name the live pull request base and head")
    author = str(pull["user"]["id"])
    if reviewer == author:
        raise ValueError("reviewer must be independent of the PR author")
    latest = {}
    for review in sorted(review_data(repo, pr), key=lambda item: item["id"]):
        account = str((review.get("user") or {}).get("id"))
        if review["state"] != "PENDING":
            latest[account] = review
    for account, attestation in (
        (owner, "authorize extension"),
        (reviewer, "reviewed nonexpressibility"),
    ):
        review = latest.get(account, {})
        required = f"Logos foundation: {attestation} {base} {head} {blob}"
        if (
            review.get("state") != "APPROVED"
            or review.get("commit_id") != head
            or (review.get("body") or "").strip() != required
        ):
            raise ValueError(f"missing current approval to {attestation}")


def authoring_only(path):
    if path.startswith(AUTHORING):
        return path.endswith(b".py") and not path.endswith(b"/__init__.py")
    if path.startswith(DOCS):
        return path.endswith(b".md")
    return False


def check(base, head):
    for oid in (base, head):
        if not re.fullmatch(r"[0-9a-f]{40}", oid) or git("cat-file", "-t", oid).strip() != b"commit":
            raise ValueError("invalid commit identity")
    if git("rev-parse", "HEAD").decode().strip() != base:
        raise ValueError("freeze gate must run from the trusted base checkout")
    paths = changed(base, head)
    if any(
        path.startswith(rule) if rule.endswith(b"/") else path == rule
        for path in paths
        for rule in CONTROLS
    ):
        raise ValueError("the proposal edits freeze controls")
    protected = {path for path in paths if not authoring_only(path)}
    if protected:
        authorize(base, head, paths)
    return len(paths), len(protected)


if __name__ == "__main__":
    try:
        count, protected = check(*sys.argv[1:])
        print(f"Freeze gate passed: {count} changed paths, {protected} protected paths")
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as error:
        print(f"Freeze gate denied: {error}", file=sys.stderr)
        sys.exit(1)
