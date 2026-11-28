# Native foundation migration boundary

The staging base is `f637e729bf91ec3c6924db95b832963e9c2b1959`.
The original reviewed specification, copied here with trailing whitespace removed, has SHA-256
`557e3b4e9a04e88de759b47232e750d6c298c6e8dacefdf459b9dcdc8fde9d01`.
The pinned historical inventory `baseline-corpus.json` used in review
has SHA-256 `a2372602b021f623f4814486523191fec28a47c6eb259b03ad6145da7407fdd5`.
It inventories 20 revisions, nine open candidate PRs and 89 direct
certificate rows. Those are historical observations about legacy artifacts.
The native stage tests the v2 contract with independently replayable fixtures.
It establishes no equivalence claims for those 89 rows.

The Python migration must produce new v2 certificates for the completed
baseline and the verified parts of historical candidates, keeping exact
targets, original axiom provenance and source association traceable.
Open and incomplete baseline items keep their historical status. The
source-binding and signed-division corrections remain on the Python work
list. The native v2 checker verifies the actual target theorem in each
certificate. A string reference to a program carries no source assurance.

The general legacy least schema has a constructive separation obligation:
for arbitrary small Q, take the predicate `(n=0 and Q) or n=1` with witness
1. A least witness yields either Q (when zero) or not-Q (when one, since
otherwise zero is a smaller witness). The schema implies excluded middle.
The finite decidable least and least-positive-divisor instances need their
own proofs preserving the original target. Check actual proposition
instantiations for finite universe assignments. Same-sort universal
self-instantiation cannot be assumed to have such an assignment.

Final freeze requires exact-head end-to-end corpus equivalence, explicit
disposition of semantic gaps and owner review. This stage introduces the
native implementation and freeze control for that review.
