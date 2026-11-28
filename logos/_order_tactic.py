"""Checked lemma application inside source-level program verification conditions.

The program VC search understands arithmetic on lengths, integer indices and
``nth`` reads.  It has no rule that recognizes an *ordered* goal or a prefix
bound: those are quantified comparisons between sequence reads, and no amount
of linear arithmetic derives them.  This module exposes the checked order
lemmas to the VC author by citing a named theorem:

* the theorem's statement is split into its universal parameters, its premises
  and its conclusion;
* the goal is unified with one conjunct of the conclusion, which fixes the
  parameters the lemma needs;
* every premise, after that instantiation, is proved by the same search from
  the path and loop-invariant facts (so each premise is checked, not assumed);
* the resulting proof term is ``TheoremRef`` eliminated by ``ForallElim`` and
  ``ImpliesElim`` and projected by ``AndElimL``/``AndElimR``.

Nothing here matches a function name or a VC name.  A citation only succeeds
when the derived conclusion is *structurally equal* to the goal.
"""
from __future__ import annotations

from logos.expr import And, Eq, ExistsNode, Expr, ForallNode, Implies, Le, Lit, Lt, Not, Nth, Or
from logos._pair_proof import _terms
from logos.helpers import structural_eq, substitute_symbols, try_unify
from logos.kernel import AndElimL, AndElimR, ForallElim, Have, HypRef, ImpliesElim, TheoremRef
from logos.proofs import ProofSearchError, _Fact, _has_fact, _sort_of, _split_implications

_DEBUG = False


def _spine(expr: Expr):
    """Split a statement into its binder/implication spine and conclusion."""
    steps = []
    while True:
        if isinstance(expr, ForallNode):
            steps.append(("forall", expr.var))
            expr = expr.body
        elif isinstance(expr, Implies):
            steps.append(("implies", expr.antecedent))
            expr = expr.consequent
        else:
            return steps, expr


def _conjuncts(expr: Expr):
    if isinstance(expr, And):
        yield from _conjuncts(expr.left)
        yield from _conjuncts(expr.right)
    else:
        yield expr


def _literal_splits(expr: Expr):
    """Every conjunct of ``expr`` with the AndElim path that reaches it."""
    if not isinstance(expr, And):
        yield expr, ()
        return
    for child, path in _literal_splits(expr.left):
        yield child, ("l", *path)
    for child, path in _literal_splits(expr.right):
        yield child, ("r", *path)


class Lemma:
    """A checked theorem exposed to the program VC search."""

    def __init__(self, theorem):
        statement = theorem.statement
        params = []
        while isinstance(statement, ForallNode):
            params.append(statement.var)
            statement = statement.body
        premises, conclusion = _split_implications(statement)
        self.theorem = theorem
        self.params = tuple(params)
        self.premises = tuple(premises)
        self.conclusion = conclusion

    def __repr__(self):
        return f"Lemma({self.theorem.name!r})"


class OrderSearchMixin:
    """Cite registered lemmas before falling back to the structural rules."""

    lemmas: tuple[Lemma, ...] = ()

    def with_lemmas(self, themes):
        self.lemmas = tuple(themes)
        return self

    def prove(self, goal, facts, depth=0):
        for fact in reversed(facts):
            if structural_eq(fact.expr, goal):
                return fact.proof
        if isinstance(goal, ForallNode):
            # The order and prefix-bound contracts are quantified statements;
            # a checked citation must replace the whole statement, not its
            # instance at one index.  The conjunctive loop invariant is
            # flattened first so every premise is proved from a named fact.
            flat, additions = self._flatten(facts)
            cited = self._cite(goal, flat, depth)
            if cited is not None:
                return self._wrapped(cited, additions)
            return super().prove(goal, facts, depth)
        if not isinstance(goal, (And, Implies, Or, ExistsNode)) and not (
            isinstance(goal, Lit) and goal.value is False
        ):
            if any(isinstance(term, Nth) for term in _terms(goal)):
                flat, additions = self._flatten(facts)
                cited = self._cite(goal, flat, depth)
                if cited is not None:
                    return self._wrapped(cited, additions)
            instantiated = self._instantiate(goal, facts, depth)
            if instantiated is not None:
                return instantiated
        return super().prove(goal, facts, depth)

    def _instantiate(self, goal, facts, depth):
        """Instantiate a universal fact by unifying its conclusion with the goal.

        The structural search only instantiates a universal fact whose body is
        not an implication, so the emitted-prefix bounds never reach the goal.
        Here the fact's antecedents are instantiated too, then each is proved
        from the same facts.  The instantiation is found from the goal's own
        shape, so no candidate enumeration is needed.
        """
        if depth > 60 or self.instantiation_budget <= 0:
            return None
        for fact in reversed(facts):
            spine, conclusion = _spine(fact.expr)
            binders = [var for kind, var in spine if kind == "forall"]
            if not binders:
                continue
            flex = {var.name for var in binders}
            substitution = try_unify(conclusion, goal, flex)
            if substitution is None:
                continue
            if any(var.name not in substitution for var in binders):
                continue
            mapping = {id(var): substitution[var.name] for var in binders}
            proof = fact.proof
            try:
                for kind, item in spine:
                    if kind == "forall":
                        proof = ForallElim(proof, substitution[item.name])
                    else:
                        premise = substitute_symbols(item, mapping)
                        proof = ImpliesElim(proof, self.prove(premise, facts, depth + 1))
            except ProofSearchError:
                continue
            return proof
        return None

    def _flatten(self, facts):
        """Expose every conjunct of every conjunctive fact, with evidence."""
        flat = list(facts)
        additions = []
        index = 0
        while index < len(flat):
            fact = flat[index]
            index += 1
            if not isinstance(fact.expr, And):
                continue
            for child, evidence in ((fact.expr.left, AndElimL(fact.proof)),
                                    (fact.expr.right, AndElimR(fact.proof))):
                if _has_fact(flat, child):
                    continue
                name = self.fresh("flat")
                flat.append(_Fact(name, child, HypRef(name)))
                additions.append((name, child, evidence))
        return flat, additions

    def _wrapped(self, proof, additions):
        for name, expression, evidence in reversed(additions):
            proof = Have(name, expression, evidence, proof)
        return proof

    def _cite(self, goal, facts, depth):
        for lemma in self.lemmas:
            for conjunct, path in _literal_splits(lemma.conclusion):
                flex = {var.name for var in lemma.params}
                instantiation = try_unify(conjunct, goal, flex)
                if instantiation is None:
                    continue
                if any(var.name not in instantiation for var in lemma.params):
                    continue
                mapping = {id(var): instantiation[var.name] for var in lemma.params}
                proofs = []
                for premise in lemma.premises:
                    concrete = substitute_symbols(premise, mapping)
                    try:
                        proofs.append(self.prove(concrete, facts, depth + 1))
                    except ProofSearchError as error:
                        if _DEBUG:
                            print(f"  cite {lemma.theorem.name}: premise failed: {error}")
                        proofs = None
                        break
                if proofs is None:
                    continue
                instance = substitute_symbols(conjunct, mapping)
                if not structural_eq(instance, goal):
                    if _DEBUG:
                        print(f"  cite {lemma.theorem.name}: instance mismatch")
                if not structural_eq(instance, goal):
                    continue
                proof = TheoremRef(lemma.theorem)
                for var in lemma.params:
                    proof = ForallElim(proof, instantiation[var.name])
                for premise in proofs:
                    proof = ImpliesElim(proof, premise)
                for step in path:
                    proof = AndElimL(proof) if step == "l" else AndElimR(proof)
                return proof
        return None


def _lemmas_named(theorems):
    return tuple(Lemma(theorem) for theorem in theorems)


_BUNDLE: tuple[Lemma, ...] | None = None


def _program_lemmas():
    """Every checked order and merge lemma, built once per process."""
    global _BUNDLE
    if _BUNDLE is None:
        from logos._merge_lemmas import _merge_lemmas
        from logos._merge_order import _merge_order

        _BUNDLE = _lemmas_named((*_merge_order(), *_merge_lemmas()))
    return _BUNDLE


def merge_search_class():
    """The sequence search extended with the checked merge lemmas."""
    from logos._sequence_proof import _SequenceSearch

    class MergeSearch(OrderSearchMixin, _SequenceSearch):
        def __init__(self):
            super().__init__()
            self.lemmas = _program_lemmas()
            self.instantiation_budget = 200

    MergeSearch.__name__ = "MergeSearch"
    return MergeSearch


__all__ = ["Lemma", "OrderSearchMixin", "_lemmas_named", "_conjuncts", "merge_search_class"]
