# Prove a Python pair count

The `logos.pair_counts` command produces source-bound total-correctness
certificates for integer-returning triangular enumeration. The source stays
in its own file and the command reads it without importing or running it.
Use an installed Logos wheel and a matching Rust `logos` binary. The command
records the translator and checker builds in the receipt.

```bash
python -m logos.pair_counts certify source.py evidence.json \
  --entry count_pairs --variant savings --outer right --accumulator count
python -m logos.pair_counts replay source.py evidence.json \
  --entry count_pairs --variant savings --outer right --accumulator count
```

`--entry` names a top-level function. `--accumulator` names the integer local
that stores the count. Match `--outer` to the endpoint visited by the outer
range. Pass `--checker` to select a binary outside `PATH`. Each command
runs the standalone checker with `check --strict` before printing
`Certified`. A replay compares the canonical typed program and mathematical
contract with a fresh translation of the original file. The source hash is
also checked, so even a source edit that preserves the translated program
requires updated evidence.

`--variant savings` counts positions `i < j` with `xs[i] > xs[j]`.
`--variant panel` counts positions `i < j` with `xs[i] > 2*xs[j]`.
Both proofs cover every list of length at most 200,000 whose elements are
integers between 1 and 1,000,000,000 inclusive. This includes every panel
permutation, since its largest possible label is its length. It includes
the empty list. The equality case adds zero in each comparison. The output
is an exact Python integer.

The proof starts at zero. With the right endpoint outside, each completed
row adds the left endpoints in `[0,j)`. With the left endpoint outside, the
difference between the prefix sums at `len(xs)` and `i+1` adds exactly the
right endpoints in `[i+1,len(xs))`. The rows partition all original pairs.
Each inner iteration proves from its actual conditional and assignment
that the accumulator changes by the indicator of its pair. The outer
invariant counts completed rows, and the inner invariant adds the visited
part of the current row. The loop bounds come from evaluating the original
`range` operands once. Each continuing iteration decreases its own
remaining range length. The checker also proves every executed index is
in bounds and every executed divisor is nonzero.

The Python fragment assumes CPython with exact built-in `list` and `int`,
the original `range` and `len`, sufficient time and memory, and no other
code mutating the input or rebinding names during execution. Each range
advances by one. Its index stays inside the loop and is never reassigned.
The source fragment supports integer locals and operations, nested ranges,
conditionals and integer return. The command reports an unsupported
construct or open obligation as `Inconclusive` and exits with status 1.
Recursive merge implementations require separate verification support.
