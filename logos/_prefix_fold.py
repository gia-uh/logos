"""Prove interval weights for parameterized integer sums by induction."""
from __future__ import annotations

import logos
from logos import Int, Seq
from logos.authoring import Fact
from logos.define import recursor
from logos.expr import ForallNode, Var
from logos.kernel import ForallElim, ForallIntro, Have, HypRef, ImpliesElim, ImpliesIntro
from logos._pair_proof import _PairSearch
from logos.proofs import ProofSearchError, _Fact
from logos.sequence import nth


def _constant_interval(weight, *, name, increment):
    """For a sequence and threshold, sum any interval with a constant weight.

    The factor-one and factor-two scans can choose different weight functions.
    The proof below uses only the fold equations and the authored hypothesis
    that every visited position in the interval has the specified weight.
    """
    total = recursor(name, lambda xs, threshold: 0,
                     lambda i, previous, xs, threshold: previous + weight(nth(xs, i), threshold),
                     parameters={"xs": Seq, "threshold": int})
    return total, _interval_lemma(total, weight, increment)


def _interval_lemma(total, weight, increment):
    if increment not in (0, 1):
        raise ValueError("interval increment must be zero or one")

    def step_fact(xs, threshold, lo, hi):
        position = Var("position", int)
        inside = (lo <= position) & (position < hi)
        return ForallNode(position, inside >> (weight(nth(xs, position), threshold) == increment))

    @logos.theorem
    def constant_interval(xs: Seq, threshold: Int, lo: Int, hi: Int):
        return logos.chain(
            0 <= lo,
            ~(hi < lo),
            step_fact(xs, threshold, lo, hi),
            total(hi, xs, threshold) == total(lo, xs, threshold) + (hi - lo) * increment,
        )

    @constant_interval.proof
    def prove_interval(p, xs, threshold, lo, hi):
        nonnegative_start = p.assume(0 <= lo)
        ordered = p.assume(~(hi < lo))
        with p.induction(hi, lo, nonnegative=ordered) as induction:
            with induction.base() as base:
                p.assume(step_fact(xs, threshold, lo, lo))
                base.finish(_linear_equality(p, p.goal))
            with induction.step() as step:
                k = step.variable
                interval = p.assume(step_fact(xs, threshold, lo, k + 1))
                hypothesis = step.hypothesis.statement.antecedent
                position = Var("visited_prefix_position", int)
                premise = (lo <= position) & (position < k)
                premise_name = p._fresh("prefix_bounds")
                prefix_bounds = Fact(p, premise, HypRef(premise_name))
                below_successor = p.linear(position < k + 1, using=[prefix_bounds.right()])
                bounds = p.and_intro(prefix_bounds.left(), below_successor)
                old_weight = ImpliesElim(ForallElim(interval.proof, position), bounds.proof)
                restricted = Fact(p, hypothesis, ForallIntro(position,
                    ImpliesIntro(premise, premise_name, old_weight)))
                earlier = p.apply(step.hypothesis, restricted)
                at_least_start = p.order("not_lt_le", k, lo, using=[step.nonnegative])
                last = p.and_intro(at_least_start, p.linear(k < k + 1))
                added = p.apply(interval, k, last)
                absolute = p.linear(0 <= k, using=[nonnegative_start, at_least_start])
                with p.negate(~(k < 0)) as nonnegative:
                    clash = p.linear(False, using=[absolute, nonnegative.assumption])
                    nonnegative.finish(clash)
                successor = p.recursor_step(total, k, nonnegative.result, xs, threshold)
                step.finish(_linear_equality(p, p.goal, successor, earlier, added))
        return induction.result

    constant_interval.name = f"{total.name}_interval_{increment}"
    return constant_interval


def _linear_equality(p, goal, *equations):
    premises = [_Fact(p._fresh("fold_equation"), equation.statement, equation.proof)
                for equation in equations]
    proof = _PairSearch()._linear_equalities(goal, premises)
    if proof is None:
        raise ProofSearchError("the supplied fold equations do not imply the interval equality")
    for premise in reversed(premises):
        proof = Have(premise.name, premise.expr, premise.proof, proof)
    return Fact(p, goal, proof)
