# Logos

## What qualifies as a domain

A Logos domain must let authors state and prove theorems about arbitrary objects of that domain. A theorem may restrict its scope through explicit hypotheses, such as “for every finite tree.” Its checked proof must establish the property for the whole stated class. A verifier that accepts many inputs but produces a fresh certificate about each individual input is an example of instance verification.

When proposing a domain, start with a theorem and the Python proof a student should be able to write. Identify the variables that range over domain objects, the hypotheses on them, and the definitions or induction principles the proof needs. For a constructive claim, show how the proof builds its witness and proves the promised property.

Before calling the domain complete, include a readable Python proof over arbitrary objects, independently replay its general certificate, and show how to apply the theorem to a concrete instance. A table of checked cases, a search that returns a witness for one input, or a general theorem about integers with no formal connection to the domain belongs in a worked example. Use those examples to illustrate and test the domain.

For graphs, a suitable theorem takes an arbitrary directed graph, a set closed under its edges, and a path starting in that set. Induction on the path proves that its endpoint also belongs to the set. A search on a particular graph can then supply a closed set and apply the theorem.
