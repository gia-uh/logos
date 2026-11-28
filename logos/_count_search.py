"""Cite the returned-count lemmas inside source verification conditions.

The ordinary VC search handles arithmetic, lengths and sequence reads.  The
count goals are equalities between folded sums, so they need a checked lemma.
The citation here extends the order citation with one extra step: a lemma may
have parameters that the goal alone does not determine (the two sorted halves,
for instance).  Those parameters are solved from the lemma's own premises
against the facts already in scope, and every premise is then proved by the
same search.

The base bundle stays the small order bundle, so the inherited citation does
not pay for the count lemmas on every ordered goal.  The count and pointwise
domain lemmas are tried only after the ordinary search has failed.
"""
from __future__ import annotations

from logos._merge_count import _merge_count_lemmas
from logos._merge_total import (_domain_lemmas, _merge_total_lemma,
                                 _merge_total_reordered_lemma, _prefix_small_lemma)
from logos._order_tactic import OrderSearchMixin, _lemmas_named, _literal_splits
from logos._pair_proof import _terms
from logos._sequence_proof import _SequenceSearch
from logos._weighted_search import _WeightedSearch, _weighted_search_factory
from logos.expr import App, Eq
from logos.helpers import substitute_symbols, try_unify
from logos.kernel import AndElimL, AndElimR, ForallElim, ImpliesElim, Symm, TheoremRef
from logos.proofs import ProofSearchError


def _count_bundle(factor=1):
    """The lemmas cited on count equalities."""
    lemmas = [lemma for lemma in _merge_count_lemmas()
              if lemma.name in {"merge_count_step", "merge_exit_count"}]
    extra = [_merge_total_lemma(factor), _merge_total_reordered_lemma(factor),
             _prefix_small_lemma(factor)]
    if factor == 2:
        from logos._panel_count import _panel_count_lemmas
        extra.extend(_panel_count_lemmas())
    return _lemmas_named((*lemmas, *extra))


def _pointwise_bundle():
    """The pointwise domain lemmas cited on a single bound goal."""
    names = {
        "domain_at", "domain_concat_at", "domain_singleton_at", "domain_slice_at",
        "domain_empty", "domain_singleton", "domain_concat", "domain_slice",
    }
    chosen = [lemma for lemma in _domain_lemmas() if lemma.name in names]
    from logos._panel_count import _panel_count_lemmas
    chosen.extend(_panel_count_lemmas())
    return _lemmas_named(tuple(chosen))


_CACHE: dict[int, tuple] = {}


def _bundles(factor=1):
    if factor not in _CACHE:
        _CACHE[factor] = (_count_bundle(factor), _pointwise_bundle())
    return _CACHE[factor]


class CountSearch(OrderSearchMixin, _WeightedSearch):
    """The merge search extended with the count and domain lemmas."""

    def __init__(self, factor=1, rank=None, laws=None, second=None):
        if rank is None or laws is None:
            from logos._rectangle_transport import _rectangle_folds
            rank = _rectangle_folds()[1]
            weight = lambda value, threshold: (
                value - threshold + 2_000_000_000 - 1
            ) // 2_000_000_000
            laws = _weighted_laws(rank, weight)
        _WeightedSearch.__init__(self, rank, laws)
        self.second_rank, self.second_laws = second if second else (None, None)
        from logos._order_tactic import _program_lemmas

        self.lemmas = _program_lemmas()
        self.count_lemmas, self.pointwise_lemmas = _bundles(factor)
        self.instantiation_budget = 200
        self.budget = 6000

    def prove(self, goal, facts, depth=0):
        try:
            return super().prove(goal, facts, depth)
        except ProofSearchError:
            flat, additions = self._flatten(facts)
            cited = None
            if isinstance(goal, Eq) and self._has_fold(goal):
                cited = self._cite_missing(goal, flat, depth)
            if cited is None:
                cited = self._cite_bundle(self.pointwise_lemmas, goal, flat, depth)
            if cited is None:
                raise
            return self._wrapped(cited, additions)

    def _extra_equations(self, applications, facts, add, depth):
        super()._extra_equations(applications, facts, add, depth)
        if self.second_rank is None:
            return
        saved = self.rank, self.laws
        self.rank, self.laws = self.second_rank, self.second_laws
        try:
            super()._extra_equations(applications, facts, add, depth)
        finally:
            self.rank, self.laws = saved

    @staticmethod
    def _has_fold(expression):
        return any(
            isinstance(term, App) and getattr(term.symbol, "recursor", None)
            for term in _terms(expression)
        )

    def _cite_bundle(self, bundle, goal, facts, depth):
        saved = self.lemmas
        self.lemmas = bundle
        try:
            return self._cite(goal, facts, depth)
        finally:
            self.lemmas = saved

    def _cite_missing(self, goal, facts, depth):
        import os
        if os.environ.get("COUNT_TRACE"):
            print("CITEMISS", str(goal)[:200], flush=True)
        for lemma in self.count_lemmas:
            for conjunct, path in _literal_splits(lemma.conclusion):
                if not isinstance(conjunct, Eq):
                    continue
                flex = {var.name for var in lemma.params}
                instantiation = try_unify(conjunct, goal, flex)
                flipped = False
                if instantiation is None and isinstance(goal, Eq):
                    instantiation = try_unify(
                        conjunct, Eq(goal.right, goal.left), flex
                    )
                    flipped = instantiation is not None
                if instantiation is None:
                    continue
                missing = flex - set(instantiation)
                if missing:
                    instantiation = self._solve(lemma, instantiation, missing, facts)
                    if instantiation is None:
                        continue
                mapping = {id(var): instantiation[var.name] for var in lemma.params}
                import os
                if os.environ.get("COUNT_TRACE") and lemma.theorem.name in {"merge_total", "merge_exit_count"}:
                    print("INST", lemma.theorem.name, {k: str(v)[:60] for k, v in instantiation.items()}, flush=True)
                proofs = []
                failed = False
                for premise in lemma.premises:
                    concrete = substitute_symbols(premise, mapping)
                    try:
                        proofs.append(self.prove(concrete, facts, depth + 1))
                    except ProofSearchError as error:
                        import os
                        if os.environ.get("COUNT_TRACE"):
                            print("PREMISE", lemma.theorem.name, str(concrete)[:140], "->", str(error).split(chr(10))[0][:120], flush=True)
                        failed = True
                        break
                if failed:
                    continue
                proof = TheoremRef(lemma.theorem)
                for var in lemma.params:
                    proof = ForallElim(proof, instantiation[var.name])
                for premise in proofs:
                    proof = ImpliesElim(proof, premise)
                for step in path:
                    proof = AndElimL(proof) if step == "l" else AndElimR(proof)
                if flipped:
                    proof = Symm(proof)
                return proof
        return None

    def _solve(self, lemma, instantiation, missing, facts):
        mapping = {
            id(var): instantiation[var.name]
            for var in lemma.params if var.name in instantiation
        }
        remaining = set(missing)
        progress = True
        while remaining and progress:
            progress = False
            for premise in lemma.premises:
                concrete = substitute_symbols(premise, mapping)
                for fact in facts:
                    substitution = try_unify(concrete, fact.expr, remaining)
                    if not substitution:
                        continue
                    instantiation.update(substitution)
                    remaining -= set(substitution)
                    mapping = {
                        id(var): instantiation[var.name]
                        for var in lemma.params if var.name in instantiation
                    }
                    progress = True
                    break
                if progress:
                    break
        if remaining:
            return None
        return instantiation


def _weighted_laws(rank, weight):
    from logos._concat_fold import _full_concat_lemma
    from logos._element_fold import _element_lemmas
    from logos._slice_fold import _slice_lemmas

    empty, singleton = _element_lemmas(rank, weight)
    return {
        "empty": empty, "singleton": singleton,
        "concat": _full_concat_lemma(rank), "slice": _slice_lemmas(rank)[1],
    }


def count_search_class(factor=1, rank=None, weight=None, second_rank=None,
                       second_weight=None):
    """The merge search class bound to one comparison factor."""
    if rank is None or weight is None:
        from logos._rectangle_transport import _rectangle_folds
        rank = _rectangle_folds()[1]
        weight = lambda value, threshold: (
            value - threshold + 2_000_000_000 - 1
        ) // 2_000_000_000
    laws = _weighted_laws(rank, weight)
    second = None
    if second_rank is not None and second_weight is not None:
        second = (second_rank, _weighted_laws(second_rank, second_weight))
    return lambda: CountSearch(factor, rank, laws, second)
