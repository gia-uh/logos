# Logos proof artifact v2

Run `logos check [--json] [--strict] FILE` or `logos inspect [--json]
[--strict] FILE` with the installed native checker. Use `-` for stdin.
Both commands return the same checked judgment for v2. Discover v2 through
`logos commands --json` at `foundation_v2`. The top-level discovery fields
retain the exact legacy protocol 1 inventory for installed v1 clients.
The input is one
UTF-8 JSON object. Order of object members does not matter. Arrays are
ordered. Reject duplicate keys, unknown fields, unknown kinds or tags, trailing
JSON, and missing required fields. There are no extension or feature switches.

## Envelope

Required members are `format: "logos-proof-v2"`,
`foundation: "logos-foundation-v1"`, `declarations: Declaration[]`, and
`target: string`. Optional `program_ref: string | null` is an opaque
external label. The kernel validates the target proof, including when it is
a VC, and reports the label as unverified. Source binding, VC generation
and receipt-to-source association belong to external tools.

Check declarations in array order and in an empty local context. IDs are
nonempty UTF-8 strings of at most 128 bytes, matched exactly, with no name
resolution or shadowing. The target must name a checked theorem.

## Terms

| tag | Remaining members |
| --- | --- |
| `var` | `index`: unsigned integer, zero for the nearest binder |
| `global` | `id`: earlier declaration identity |
| `universe` | `level`: unsigned 32-bit integer |
| `pi` | `domain: Term`, `body: Term` under one new binder |
| `lambda` | `domain: Term`, `body: Term` under one new binder |
| `app` | `function: Term`, `argument: Term` |

Applications associate to the left and bind one argument each. All terms
in the wire are explicit, including binder domains, type arguments and
concrete universe levels. `U_i : U_(i+1)` with checked successor. Pi sorts
are the maximum of domain and codomain sorts. Conversion uses beta,
transparent unfolding, and generated iota. There is no cumulativity or eta.

## Declarations

| kind | Remaining members |
| --- | --- |
| `definition` | `id: string`, `type: Term`, `body: Term` |
| `theorem` | `id: string`, `type: Term`, `body: Term` |
| `postulate` | `id: string`, `type: Term`, `origin: string` (nonblank) |
| `inductive` | `id: string`, `parameters: Term[]`, `indices: Term[]`, `sort: u32`, `constructors: Constructor[]`, `eliminators: Eliminator[]` |

Theorems are checked before their bodies are hidden. Postulate origin is
reported as supplied provenance. There are no unnamed axioms or built-in
domain declarations.

A telescope array lists binder domains oldest first, each using earlier
binders in scope. The family header is the parameter telescope followed by
the index telescope, ending in `U_sort`. The family ID becomes available
for fields within its own block. The family header and constructor telescope
cannot reference any constructor or eliminator in that block.

A constructor is `{id, fields: Term[], indices: Term[]}`. Its fields are
scoped over the family parameters and earlier fields. Its result indices are
scoped over parameters and all fields. The checker supplies the saturated
result family with the original parameters. A recursive field must expose
a direct, saturated family at unchanged parameters, with no family
occurrences in its indices or parameter terms. An earlier transparent alias
may expose that shape. Indirect, erased or multiple written occurrences are
rejected. Constructor result indices cannot mention the family. Field
sorts must be no greater than the family sort.

An eliminator is `{id, sort: u32}`. The sort specifies the output universe.
The kernel derives and type-checks its signature. Supply arguments in this
order: parameters, motive (indices then scrutinee), one method per
constructor in declaration order, indices, scrutinee. Each method binds all
fields first, then one induction hypothesis per direct recursive field in
field order. The expected indices are instantiated using the preceding
actual fields. Only a saturated eliminator with a matching saturated
constructor scrutinee reduces. Additional applications may follow the
saturated call. A neutral scrutinee remains neutral. The wire has no slots
for custom signatures, equations, positivity certificates or rewrite rules.

## Result and rejection

Success with `--json` writes one object to stdout with `protocol_version: 2`,
`format`, `foundation`, `status: "verified"`, `target`, `type`
(the checked declared type), `assumptions`, and
`unverified_program_ref: string | null`. Each assumption is
`{id, type, origin}`; records are sorted by ID, including transitive
references through declared types, transparent and opaque bodies, and
generated signatures and family blocks. All declarations are checked
even if they are unreachable from the target. Strict mode requires zero
reachable postulates. It writes the same result with `status: "policy_denied"`
and exits 3 when any are reachable. No policy allowlist is accepted.

Exit 0 is success, 1 is invalid input, resource exhaustion or I/O failure,
and 2 is invalid usage (including v2 Markdown inspection). JSON diagnostics
go to stderr with `status: "error"`, `error`, and `protocol_version` (2
for a v2 checking failure after format dispatch, 1 for command and envelope
errors). Limits include 1 MiB of v2 input, 4096 top-level declarations,
32 entries for parameter-plus-index and parameter-plus-field telescopes,
32 constructors and 32 eliminators per family, bounded parse/term/reduction
depth, and 250,000 kernel work units. Emit compact certificates and handle
resource rejection without treating it as verification.

## Sharing and work accounting

Within one verification the checker interns terms: two terms that are
syntactically identical after typing share one canonical node, and comparing
them by identity succeeds in zero logical work units. The 250,000-unit limit
therefore bounds the kernel's syntactic work, not identity hits; an artifact
whose conversion is settled entirely by shared identity consumes no work and
is not stopped by the limit. A comparison between distinct nodes still pays
the stock work, one tick per weak-head step and one per structural pair, so
the limit remains enforced for every artifact that cannot be short-circuited.
Sharing is verification-scoped and released when checking ends; no node is
retained across artifacts.

`logos-proof-v1` explicitly selects the historical checker and its legacy
policy and result schema. Any unrecognized format is rejected. Failed v2
checking never invokes legacy rules.

## Replay fixtures

Fixture paths are relative to the repository and live in
[`checker/tests/fixtures/foundation/`](../tests/fixtures/foundation/).

| File | Expected outcome |
| --- | --- |
| `dependent-identity.json` | Strict exit 0, dependent Pi and binder lifting |
| `equality-transport.json` | Strict exit 0, derived equality elimination on a neutral proof |
| `changing-index.json` | Strict exit 0, indexed recursion, later dependent field, partial application, alias unfolding and iota |
| `unreachable.json` | Strict exit 0 with no assumptions |
| `conditional.json` | Exit 0 normally, strict exit 3 with `assumed_nat` through an opaque theorem |
| `bad-universe.json` | Exit 1, universe self-typing |
| `bad-positivity.json` | Exit 1, negative occurrence |

```bash
cargo install --locked --path checker --root /tmp/logos-foundation
/tmp/logos-foundation/bin/logos check --strict --json checker/tests/fixtures/foundation/changing-index.json
/tmp/logos-foundation/bin/logos check --strict --json checker/tests/fixtures/foundation/conditional.json
```
