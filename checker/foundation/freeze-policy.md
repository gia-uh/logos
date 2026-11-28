# Foundation freeze policy

The reviewed specification is pinned in this directory. The native kernel
stage establishes the gate. Final freeze still requires an adequacy review
against the pinned migration corpus and an owner decision. The bootstrap
integration PR requires explicit human review before landing because its
base has no trusted freeze workflow.

For subsequent proposals the gate runs from the PR base, reads proposed
Git trees as data and defaults to denial for changes outside the listed
frontend and documentation trees. This covers the native checker, build
inputs, dependency locks, tests for the native kernel and governance.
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
current head and have exactly the corresponding body below. Rerun the
trusted job after approvals are submitted.

```text
Logos foundation: authorize extension BASE_SHA HEAD_SHA EVIDENCE_BLOB_SHA
Logos foundation: reviewed nonexpressibility BASE_SHA HEAD_SHA EVIDENCE_BLOB_SHA
```

Reviews bind to the live PR base, head and exact evidence blob. CI
authenticates review attribution through the GitHub API. The reviewer
assesses the mathematical argument. Missing variables, reviews, API
results or evidence fail closed.

GitHub merge enforcement requires settings outside this repository tree.
A `pull_request_target` job runs trusted base code. Its result is posted as
a status on the reviewed head, since the workflow runs with the base
commit as its context. Repository writers with status-writing credentials
or administrators can bypass or spoof an ordinary status. To enforce the
gate, restrict direct pushes and bypass, require independent review and use
an up-to-date base and a required workflow from a protected policy repository or an exclusive
status app whose credential a proposed workflow cannot use. Protect the
repository variables and the policy workflow separately. Verify the actual
rule configuration and bypass actors before claiming owner-only merge
enforcement.
