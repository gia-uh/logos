"""Checked proof search for lengths and projections of functional sequences."""
from __future__ import annotations

from logos.core_laws import law_statement
from logos.expr import Div, Implies, Le, Lit, Lt, _StructuredTerm
from logos.kernel import CoreLaw, Have, HypRef, ImpliesElim, Linear
from logos._pair_proof import _PairSearch, _terms
from logos.proofs import ProofSearchError, _Fact, _clone, _fraction_text, _has_fact, farkas, verification_conditions


_LENGTH_LAWS = {
    "empty": "seq_empty_len",
    "singleton": "seq_singleton_len",
    "concat": "seq_concat_len",
    "slice": "seq_slice_len",
}


class _SequenceSearch(_PairSearch):
    def _law(self, goal, facts, depth):
        direct = super()._law(goal, facts, depth)
        if direct is not None or not isinstance(goal, (Le, Lt)):
            return direct
        expanded, evidence = self._length_facts(goal, facts, depth)
        weights = farkas(goal, [(item.name, item.expr) for item in expanded])
        if weights is None:
            return None
        proof = Linear(goal, tuple((name, _fraction_text(value)) for name, value in weights.items()))
        for name, proposition, item in reversed(evidence):
            proof = Have(name, proposition, item, proof)
        return proof

    def _antisymmetry(self, goal, facts, depth):
        expanded, evidence = self._length_facts(goal, facts, depth)
        proof = self._linear_equalities(goal, expanded)
        if proof is not None:
            for name, proposition, item in reversed(evidence):
                proof = Have(name, proposition, item, proof)
            return proof
        return super()._antisymmetry(goal, facts, depth)

    def _length_facts(self, goal, facts, depth):
        expanded = list(facts)
        evidence = []
        terms = [term for expression in (goal, *(fact.expr for fact in facts)) for term in _terms(expression)]

        def expose(law, args):
            proposition = law_statement(law, args)
            proof = CoreLaw(law, args)
            try:
                while isinstance(proposition, Implies):
                    premise = self._base_proof(proposition.antecedent, expanded, depth + 1)
                    proof = ImpliesElim(proof, premise)
                    proposition = proposition.consequent
            except ProofSearchError:
                return
            if not _has_fact(expanded, proposition):
                name = self.fresh("sequence")
                expanded.append(_Fact(name, proposition, HypRef(name)))
                evidence.append((name, proposition, proof))

        for term in terms:
            if isinstance(term, Div) and isinstance(term.right, Lit) and term.right.value == 2:
                expose("div_floor_lower", (term.left, term.right, Lit(1)))
                expose("div_lt", (term.left, term.right))
        for term in terms:
            if not isinstance(term, _StructuredTerm):
                continue
            law = _LENGTH_LAWS.get(term.op)
            if law is not None:
                expose(law, term.args)
        return expanded, evidence

    def _base_proof(self, goal, facts, depth):
        solver = _PairSearch()
        solver.counter = self.counter
        proof = solver.prove(goal, _clone(facts), depth)
        self.counter = solver.counter
        return proof


def _prove_functional_program(program, search=_SequenceSearch):
    proofs = {}
    for name, goal in verification_conditions(program).items():
        try:
            proofs[name] = search().prove(goal, [])
        except ProofSearchError as error:
            raise ProofSearchError(f"{program.name}.{name}: {error}") from error
    program.obligations = proofs
    return program
