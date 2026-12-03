# Foundation freeze policy

The reviewed specification is pinned in this directory. The native kernel
stage establishes the gate. Final freeze still requires an adequacy review
against the pinned migration corpus and an owner decision. The bootstrap
integration PR requires explicit human review before landing because its
base has no trusted freeze workflow.

For subsequent proposals the gate runs from the PR base, reads proposed
Git trees as data and defaults to denial for changes outside the listed
authoring and documentation paths. Ordinary theorem and tactic modules can
supply candidate proofs. The protected files include Python checker invocation,
strict policy, receipt reporting, VC/source association, the native checker,
build and installation inputs, locked dependencies, test harnesses and governance.
Native CI checks exact target and type against the compiled binary's JSON
and zero reachable assumptions, independently of Python authoring code.
Python remains executable code in its caller's process. The path gate alone
cannot sandbox malicious Python or establish the truth of Python receipts.
Changes to the gate, its policy or workflows are denied from this path,
even alongside a proposed rule extension. Maintain governance via an
independently controlled repository settings or policy process.

A foundational extension requires a separate proposal identifying the exact
statement or judgment and stating the old rules and assumptions under
which it is nonexpressible. Commit the evidence at
`checker/foundation/extensions/nonexpressibility.md`. Supply a formal
separation argument, model/countermodel, or equivalent rigorous evidence.
The independent reviewer checks the reasoning and applicability, records
the review in the PR, then submits an approval attestation. Failed proof
search, resource exhaustion and certificate length do not establish
nonexpressibility. The project owner makes the separate authorization
decision. A conformance fix that restores existing specified behavior
requires its own independent review, a regression test, and a separate
controlled maintenance process before changing a frozen checker. This
gate provides no `bug fix` flag that can bypass extension review.

Configure repository variables `FOUNDATION_OWNER_ID` and
`FOUNDATION_REVIEWER_ID` with two distinct numeric GitHub account IDs through
a trusted repository administrator. The reviewer must also differ from
the PR author. Keep those variables unset until these roles are established.
The latest submitted review by each configured account must approve the
current head and have exactly the corresponding body below. A later
dismissal or other submitted review supersedes a previous approval.

```text
Logos foundation: authorize extension BASE_SHA HEAD_SHA EVIDENCE_BLOB_SHA
Logos foundation: reviewed nonexpressibility BASE_SHA HEAD_SHA EVIDENCE_BLOB_SHA
```

Reviews bind to the live PR base, head and exact evidence blob. CI
authenticates review attribution through the GitHub API. The reviewer
assesses the mathematical argument. Missing variables, reviews, API
results or evidence fail closed. GitHub authenticates the account ID and
review state. Configuration assigns the role, and mathematical review is
a human judgment.

After the bootstrap is on main, the trusted workflow evaluates new and
updated PRs. It also reconciles submitted and dismissed reviews against
the live API every ten minutes, subject to GitHub scheduling delays. A
maintainer can dispatch an immediate recheck from main for a PR number.
The workflow fetches proposed Git objects as data and executes only
scripts on main. It avoids running a privileged job from a PR-controlled
`pull_request_review` workflow. Reconciliation is asynchronous, so a
previous success can be visible until the next run. Any authoritative
merge gate must revalidate live review state as part of the merge decision.

GitHub merge enforcement requires settings outside this repository tree.
The trusted workflow posts a status on the reviewed head.
It uses read access to contents and pull requests, and write access to
commit statuses. Repository writers with status-writing credentials
or administrators can bypass or spoof an ordinary status. To enforce the
gate, restrict direct pushes and bypass, require independent review and use
an up-to-date base and a required workflow from a protected policy repository or an exclusive
status app whose credential a proposed workflow cannot use. Protect the
repository variables and the policy workflow separately. Verify the actual
rule configuration and bypass actors before claiming owner-only merge
enforcement.

The later Python migration changes protected bridge paths. Its integration
requires a separate owner-reviewed transition, with exact-head corpus and
receipt evidence and independently controlled approval of the bridge change.
This policy does not treat a bridge migration as evidence for a new kernel
rule or authorize changes to the v2 foundation.
