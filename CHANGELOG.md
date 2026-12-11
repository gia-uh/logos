# Changelog

## [Unreleased]

### Proof kernel

- Build Python proofs for the twelve v1 core laws `eq_symm`, `lt_trans`,
  `lt_neq`, `lt_decidable`, `lt_dne`, `not_lt_le`,
  `eq_of_not_lt_not_lt`, `le_total`, `lt_add_one_le`, `sorted_lower`,
  `sorted_upper` and `sorted_gap`. Each lemma is closed with explicit
  quantification, cited through `theorem_ref` and `forall_elim`, and checks
  strictly with zero custom axioms. No lemma cites a retired law, directly or
  through a dependency. The authoring route and the Rust branches are
  unchanged in this stage.

## [0.2.0] - 2026-12-03

### Native foundation and book

- Replay reviewed foundation v2 certificates with the standalone checker,
  including dependent types, equality transport and indexed data. Strict
  checking reports reachable assumptions. Existing authoring and domain
  certificates continue to use v1.
- The English book explains how to replay both formats and interpret their
  verdicts, including policy denials and invalid certificates.

### Checker

- Reconstruct a program contract as `requires → (result = call → ensures)`
  even when the postcondition is trivially true. The previous branch replaced
  the implication with the bare equality and claimed every result equals the
  call.
- Normalize literal integer division with Python's floor instead of the
  truncated BigInt quotient, so signed operands agree with `//` in the
  translated subset. A zero divisor is still refused.

### Proof compilation

- Persist one compiled Python proof term per eligible authored lemma in the
  user cache and reuse it across interpreters. A record is keyed by the
  statement, declarations, proof source and code, live theorem and axiom
  bindings, and the Logos compiler digest. Every `check()` still sends the
  complete artifact to the Rust checker; corrupt or stale records execute
  again, and `LOGOS_CACHE=off` or `LOGOS_CACHE_DIR` controls the cache.

## [0.1.0] - 2026-11-27

First public release. The Python distribution is `logos-ai`, imported as
`logos`; the standalone checker is the `logos` executable built from
`checker/`.

### Proof kernel and portable format

- Trusted proof kernel with 14 inference rules, checked by an independent Rust
  verifier that recomputes every conclusion and never runs Python.
- Portable `logos-proof-v1` certificates, read offline with `logos check`,
  `logos check --strict`, `logos inspect` and `logos inspect --json`.
- `logos commands --json` publishes the bundle grammar and all 42
  checker-owned laws, with drift tests against the Rust table and the Python
  schema.
- Strict integer order in the portable core (`lt`) with the checker-owned laws
  `lt_irrefl`, `lt_trans`, `lt_add` and `lt_neq`, and the `t.order()` tactic.
- Checker-owned order, half-interval and sortedness laws with explicit
  soundness arguments.
- Integer order and positivity laws: `mul_pos`, `mul_eq_one`, `mul_nonneg`,
  `div_nonneg`, `div_lt`, `lt_succ_fwd`, `lt_succ_rev`,
  `eq_of_not_lt_not_lt` and `lt_decidable`.
- Checked rational linear-arithmetic certificates (`linear`) and checked local
  facts (`have`).
- Scoped existential elimination (`exists_elim`) and equality substitution
  (`eq_subst`) in the portable core.
- Integer induction (`induction`) and least element (`least`) over a lower
  bound.
- Primitive-recursive integer definitions (`recursor`, `recursor_base`,
  `recursor_step`) with a predecessor-only recursive-call check.
- Finite integer sequences, `len`, `nth`, `sorted` and non-strict order in the
  portable core.
- Source-bound loop programs with `program_ref`, recomputed loop obligations,
  read bounds and a termination variant.
- Named `requires`, `ensures`, `invariant` and `decreases` clauses in the
  portable program, with the checker recomputing their conjunction against the
  single proposition it checks.
- Checked direct calls: the artifact carries the callee program, its clauses,
  the actual arguments and the call-site contract. The checker verifies callees
  before callers, rejects cycles, and uses a callee postcondition only after
  replaying its program.
- Mutation tests for wrong midpoints, wrong invariants, forged program bodies
  and missing obligations, plus forged, missing, mismatched, stale and cyclic
  callee artifacts.

### Authoring

- `logos.theorem` / `logos.prove` — proof validation at definition time.
- `@logos.define` — symbolic function definitions with auto-generated axioms.
- `logos.extern` — axiom declarations for external functions.
- Book-style proofs: `@logos.definition`, `Prop`, `Int`, and an authoring
  context with `assume`, `obtain`, `ring(using=...)` and `witness`.
- Structured authoring failures with the failing source line, expected goal,
  opened equalities and machine-readable `details`.
- Authoring diagnostics that render inequalities, products, quotients and
  sequence reads with the same notation as the book.
- Bundled tactics: `ring`, `linarith`, `decide`, `intro`, `assumption`,
  `exact`, `apply`, `split`, `left`, `right`, `witness`, `unfold`, `refl`,
  `rewrite`, `eval_`, `norm_num`.
- Tactic combinators: `then`, `first`, `try_`, `repeat`, `all_goals`.

### Domains and programs

- `@logos.function` with `@f.requires`, `@f.ensures`, `@f.invariant` and
  `@f.decreases` — declare a contract beside an ordinary function, with
  immediate source-lined syntax rejection and no runtime checks or wrapper.
  Clauses bind parameters, the result and loop-head locals by name.
- `logos.contract` / `@logos.theorem(about=...)` — the original contract form,
  retained for the single-return, branch and loop fragments.
- `logos.program_contract`, sequence helpers and the total-correctness binary
  search example.
- `logos.domains.logic_puzzles` with Knights and Knaves, and the guided proof
  entry points.
- `logos.domains.number_theory`: transparent `divides`, `prime` and
  `factorial`, plus checked lemmas from divisibility through Euclid's theorem.
- A checked interval domain, `logos.domains.intervals`, with transparent
  definitions, four lemmas and a goal-level linear tactic.
- `logos example primes`: a strict certificate that every integer `n >= 2` has
  a prime above it, plus the script that rebuilds it.

### Book and documentation

- One English Scriptorium book, executable end to end, from the first checked
  proof through number theory to Euclid's theorem.
- The English binary-search chapter now starts with `first`, then a guarded
  caller and its refusal, then binary search with named invariants, a named
  variant and the three mutation controls. The production-contract chapter and
  its strict `punycode.adapt` certificate remain.
- The English Developer Guide and a generated Public API Reference, with a rift
  gate over every public class, function and method.
- The finite-graph chapter was removed until the library grows a graph domain;
  its published URL now redirects to the binary-search chapter.
- The book builds the public site, the PDF, the old Quarto redirects and the
  offline reading bundled in the wheel.
- `python -m logos book` and `logos.book` expose the bundled offline reading,
  with `--pdf`, `--open`, `--serve`, `--path` and `--json`.

### Packaging

- The release wheel and sdist carry the rendered HTML book, its PDF and a
  manifest with their SHA-256 digests.
- MIT license shipped as `LICENSE` and declared with PEP 639 metadata.
- `RELEASING.md` records the build order, the artifact gates and the supported
  targets.
