"""Produce checked proof terms for the arithmetic in triangular enumeration."""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations

from logos.core_laws import law_statement
from logos.expr import Add, And, App, Div, Eq, Expr, ForallNode, Implies, Le, Lit, Lt, Mul, Not, Nth, Sub, Var
from logos.helpers import structural_eq, substitute_symbols
from logos.kernel import AndElimL, AndElimR, CoreLaw, EqSubst, ForallElim, Have, HypRef, ImpliesElim, Linear, RecursorBase, RecursorStep, Refl
from logos.proofs import ProofSearchError, _Fact, _Search, _clone, _constraint, _fraction_text, _has_fact, _linear, _merge, farkas, verification_conditions


def _terms(expression):
    yield expression
    for field in getattr(expression, "__dataclass_fields__", ()):
        value = getattr(expression, field)
        if isinstance(value, Expr):
            yield from _terms(value)
        elif isinstance(value, (tuple, list)):
            for child in value:
                if isinstance(child, Expr):
                    yield from _terms(child)


class _PairSearch(_Search):
    def _law(self, goal, facts, depth):
        direct = super()._law(goal, facts, depth)
        if direct is not None or not isinstance(goal, (Le, Lt)):
            return direct
        strict_order = []
        for fact in facts:
            if isinstance(fact.expr, Lt):
                a, b = fact.expr.left, fact.expr.right
                shifted = Le(a + 1, b)
                law = "lt_succ_le"
            elif isinstance(fact.expr, Not) and isinstance(fact.expr.operand, Lt):
                a, b = fact.expr.operand.left, fact.expr.operand.right
                shifted = Le(b, a)
                law = "not_lt_le"
            else:
                continue
            if not _has_fact(facts, shifted):
                strict_order.append((self.fresh("integer_step"), shifted,
                                     ImpliesElim(CoreLaw(law, (a, b)), fact.proof)))
        available = [(fact.name, fact.expr) for fact in facts]
        available.extend((name, proposition) for name, proposition, _ in strict_order)
        wanted = _constraint(goal)
        certificate = None
        if wanted is not None:
            for name, proposition in reversed(available):
                known = _constraint(proposition)
                if (known is not None and known.coeffs == wanted.coeffs
                        and known.constant == wanted.constant and (known.strict or not wanted.strict)):
                    certificate = {name: Fraction(1)}
                    break
        if certificate is None:
            certificate = next((result for premise in reversed(available)
                                if (result := farkas(goal, [premise])) is not None), None)
        if certificate is None:
            certificate = farkas(goal, available)
        if certificate is None:
            return None
        proof = Linear(goal, tuple((name, _fraction_text(weight)) for name, weight in certificate.items()))
        for name, proposition, evidence in reversed(strict_order):
            if name in certificate:
                proof = Have(name, proposition, evidence, proof)
        return proof

    def _antisymmetry(self, goal, facts, depth):
        simple = super()._antisymmetry(goal, facts, depth)
        if simple is not None:
            return simple
        if not any(isinstance(term, App) and getattr(term.symbol, "recursor", None)
                   for term in _terms(goal)):
            return None

        premises = list(facts)
        derived = []

        def add(expression, proof):
            if not _has_fact(premises, expression):
                name = self.fresh("count")
                premises.append(_Fact(name, expression, HypRef(name)))
                derived.append((name, expression, proof))

        def subterms(kind):
            result = []
            for expression in [goal, *(fact.expr for fact in premises if isinstance(fact.expr, Eq))]:
                for term in _terms(expression):
                    if isinstance(term, kind) and not any(structural_eq(term, item) for item in result):
                        result.append(term)
            return result

        def with_derived_facts(proof):
            for name, expression, evidence in reversed(derived):
                proof = Have(name, expression, evidence, proof)
            return proof

        # The outer step introduces an inner sum, so one more pass can expose
        # the defining equations of those newly introduced terms.
        for _ in range(self._equation_rounds()):
            applications = subterms(App)
            self._extra_equations(applications, premises, add, depth)
            result = self._linear_equalities(goal, premises)
            if result is not None:
                return with_derived_facts(result)
            for application in applications:
                self._expose_equation(application, premises, add, depth)

        for quotient in subterms(Div):
            self._prove_indicator(quotient, premises, add, depth)

        for left, right in combinations(subterms(App), 2):
            equation = self._congruent_application(left, right, premises, depth)
            if equation is not None:
                add(Eq(left, right), equation)

        proof = self._linear_equalities(goal, premises)
        if proof is None:
            proof = super()._antisymmetry(goal, premises, depth)
        if proof is None:
            return None
        return with_derived_facts(proof)

    def _equation_rounds(self):
        return 2

    def _extra_equations(self, applications, facts, add, depth):
        pass

    def _linear_equalities(self, goal, facts):
        basis = {}

        def coefficients(equality):
            left, right = _linear(equality.left), _linear(equality.right)
            if left is None or right is None:
                return None
            result = _merge(left[0], right[0], -1)
            if left[1] != right[1]:
                result[("constant",)] = left[1] - right[1]
            return result

        def reduce(vector, combination):
            vector = dict(vector)
            combination = dict(combination)
            while vector:
                key = min(vector)
                if key not in basis:
                    break
                row, evidence = basis[key]
                scale = vector[key] / row[key]
                vector = _merge(vector, {atom: scale * weight for atom, weight in row.items()}, -1)
                combination = _merge(combination, {name: scale * weight for name, weight in evidence.items()}, -1)
            return vector, combination

        for fact in facts:
            if not isinstance(fact.expr, Eq):
                continue
            vector = coefficients(fact.expr)
            if vector:
                reduced, labels = reduce(vector, {fact.name: Fraction(1)})
                if reduced:
                    basis[min(reduced)] = reduced, labels
        target = coefficients(goal)
        if target is None:
            return None
        remainder, negated_labels = reduce(target, {})
        if remainder:
            return None
        upper = Linear(Le(goal.left, goal.right), tuple((name, _fraction_text(-weight))
                                                       for name, weight in negated_labels.items()))
        lower = Linear(Le(goal.right, goal.left), tuple((name, _fraction_text(weight))
                                                       for name, weight in negated_labels.items()))
        law = CoreLaw("le_antisymm", (goal.left, goal.right))
        return ImpliesElim(ImpliesElim(law, upper), lower)

    def _expose_equation(self, application, facts, add, depth):
        function = application.symbol
        if not getattr(function, "recursor", None):
            return
        argument, *fixed = application.args
        base, step, previous = function.recursor
        substitutions = {id(var): value for var, value in zip(function.params[1:], fixed)}
        if isinstance(argument, Lit) and argument.value == 0:
            equation = Eq(application, substitute_symbols(base, substitutions))
            add(equation, RecursorBase(function, tuple(fixed)))
        elif isinstance(argument, Add) and structural_eq(argument.right, Lit(1)):
            predecessor = argument.left
            try:
                nonnegative = self.prove(Not(Lt(predecessor, Lit(0))), facts, depth + 1)
            except ProofSearchError:
                return
            substitutions[id(function.params[0])] = predecessor
            substitutions[id(previous)] = function(predecessor, *fixed)
            equation = Eq(application, substitute_symbols(step, substitutions))
            add(equation, RecursorStep(function, predecessor, nonnegative, tuple(fixed)))

    def _congruent_application(self, left, right, facts, depth):
        if left.symbol is not right.symbol:
            return None
        changed = [index for index, (a, b) in enumerate(zip(left.args, right.args)) if not structural_eq(a, b)]
        if not changed or any(left.symbol.params[index].type is not int for index in changed):
            return None
        current = list(left.args)
        proof = Refl(left)
        for index in changed:
            equality = super()._antisymmetry(Eq(current[index], right.args[index]), facts, depth)
            if equality is None:
                return None
            place = Var(self.fresh("congruent"), int)
            current[index] = place
            template = Eq(left, App(left.func_name, list(current), left.symbol))
            proof = EqSubst(equality, place, template, proof)
            current[index] = right.args[index]
        return proof

    def _prove_indicator(self, quotient, facts, add, depth):
        numerator, width = quotient.left, quotient.right
        if not isinstance(width, Lit) or width.value <= 0:
            return
        reads = [term for term in _terms(numerator) if isinstance(term, Nth)]
        for read in reads:
            for fact in tuple(facts):
                if not isinstance(fact.expr, ForallNode):
                    continue
                body = substitute_symbols(fact.expr.body, {id(fact.expr.var): read.index})
                if not isinstance(body, Implies) or not any(structural_eq(term, read) for term in _terms(body.consequent)):
                    continue
                try:
                    bounds = self.prove(body.antecedent, facts, depth + 1)
                except ProofSearchError:
                    continue
                local = ImpliesElim(ForallElim(fact.proof, read.index), bounds)
                if isinstance(body.consequent, And):
                    add(body.consequent.left, AndElimL(local))
                    add(body.consequent.right, AndElimR(local))
                else:
                    add(body.consequent, local)

        # Integer comparison facts supply closed lower bounds for the interval.
        for fact in tuple(facts):
            if isinstance(fact.expr, Lt):
                a, b = fact.expr.left, fact.expr.right
                add(Le(a + 1, b), ImpliesElim(_law("lt_succ_le", a, b), fact.proof))
            elif isinstance(fact.expr, Not) and isinstance(fact.expr.operand, Lt):
                a, b = fact.expr.operand.left, fact.expr.operand.right
                add(Le(b, a), ImpliesElim(_law("not_lt_le", a, b), fact.proof))

        for bit in (0, 1):
            quotient_value = Lit(bit)
            arguments = (numerator, width, quotient_value)
            law = law_statement("div_floor_interval", arguments)
            evidence = _law("div_floor_interval", *arguments)
            conclusion = law
            try:
                while isinstance(conclusion, Implies):
                    premise = self.prove(conclusion.antecedent, _clone(facts), depth + 1)
                    evidence = ImpliesElim(evidence, premise)
                    conclusion = conclusion.consequent
            except ProofSearchError:
                continue
            add(conclusion, evidence)
            return


def _law(name, *arguments):
    from logos.kernel import CoreLaw
    return CoreLaw(name, arguments)


def _prove_pair_program(program):
    """Check the row and total recurrences at the actual translated writes."""
    proofs = {}
    for name, goal in verification_conditions(program).items():
        try:
            proofs[name] = _PairSearch().prove(goal, [])
        except ProofSearchError as error:
            raise ProofSearchError(f"{name}: {error}") from error
    program.obligations = proofs
    return program
