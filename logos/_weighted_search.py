"""Apply checked fold equations inside functional program invariants."""
from __future__ import annotations

from logos._concat_fold import _full_concat_lemma
from logos._element_fold import _element_lemmas
from logos._pair_proof import _terms
from logos._sequence_proof import _SequenceSearch
from logos._slice_fold import _slice_lemmas
from logos.expr import App, Eq, ForallNode, Implies, Len, _StructuredTerm
from logos.helpers import structural_eq, substitute_symbols
from logos.kernel import ForallElim, ImpliesElim, TheoremRef
from logos.proofs import ProofSearchError, _has_fact


class _WeightedSearch(_SequenceSearch):
    def __init__(self, rank, laws):
        super().__init__()
        self.rank = rank
        self.laws = laws

    def _equation_rounds(self):
        return 4

    def _extra_equations(self, applications, facts, add, depth):
        relevant = [term for term in applications if term.symbol is self.rank]
        thresholds = []
        for _, _, threshold in (term.args for term in relevant):
            if not any(structural_eq(threshold, prior) for prior in thresholds):
                thresholds.append(threshold)
        for fact in tuple(facts):
            quantified = fact.expr
            if not isinstance(quantified, ForallNode) or quantified.var.type is not int:
                continue
            if not isinstance(quantified.body, Eq) or not any(
                isinstance(term, App) and term.symbol is self.rank for term in _terms(quantified.body)
            ):
                continue
            for threshold in thresholds:
                body = substitute_symbols(quantified.body, {id(quantified.var): threshold})
                add(body, ForallElim(fact.proof, threshold))
        for application in relevant:
            bound, sequence, threshold = application.args
            if (not isinstance(sequence, _StructuredTerm) or not isinstance(bound, Len)
                    or not structural_eq(bound.seq, sequence) or sequence.op not in self.laws):
                continue
            lemma = self.laws[sequence.op]
            proposition = lemma.statement
            evidence = TheoremRef(lemma)
            for argument in (*sequence.args, threshold):
                assert isinstance(proposition, ForallNode)
                proposition = substitute_symbols(proposition.body, {id(proposition.var): argument})
                evidence = ForallElim(evidence, argument)
            premises = []
            while isinstance(proposition, Implies):
                premises.append(proposition.antecedent)
                proposition = proposition.consequent
            if _has_fact(facts, proposition):
                continue
            try:
                for premise in premises:
                    assertion = _SequenceSearch().prove(premise, facts, depth + 1)
                    evidence = ImpliesElim(evidence, assertion)
            except ProofSearchError:
                continue
            add(proposition, evidence)


def _weighted_search_factory(rank, weight):
    empty, singleton = _element_lemmas(rank, weight)
    laws = {"empty": empty, "singleton": singleton,
            "concat": _full_concat_lemma(rank), "slice": _slice_lemmas(rank)[1]}
    return lambda: _WeightedSearch(rank, laws)
