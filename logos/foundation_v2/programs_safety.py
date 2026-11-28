"""Supplement the frozen program VCs with source division definedness."""
from __future__ import annotations

from dataclasses import fields

from logos.expr import App, Div, Eq, Expr, Implies, Lit, Not
from logos.helpers import structural_eq, substitute_symbols
from logos.programs import Assign, Call, If, Program, Return, While
from logos.proofs import _close


def _divisors(expression: Expr):
    if isinstance(expression, Div):
        if not isinstance(expression.right, Lit) or expression.right.value == 0:
            yield expression.right
    for field in fields(expression):
        value = getattr(expression, field.name)
        if isinstance(value, Expr):
            yield from _divisors(value)
        elif isinstance(value, (tuple, list)):
            for element in value:
                if isinstance(element, Expr):
                    yield from _divisors(element)


def _division_conditions(program: Program) -> dict[str, Expr]:
    """Prove that evaluated denominators are nonzero on each source path."""
    goals = {}
    variables = {item.name: item.var for item in (*program.params, *program.locals)}

    def evaluated(expression, path, state):
        for divisor in _divisors(expression):
            value = substitute_symbols(divisor, state)
            goal = _close(program, Implies(path, Not(Eq(value, Lit(0)))))
            if not any(structural_eq(goal, old) for old in goals.values()):
                goals[f"division{len(goals)}.nonzero"] = goal
        return substitute_symbols(expression, state)

    def walk(statements, path, state):
        if not statements:
            return
        first, *rest = statements
        if isinstance(first, Assign):
            value = evaluated(first.value, path, state)
            walk(rest, path, {**state, id(variables[first.name]): value})
        elif isinstance(first, If):
            guard = evaluated(first.condition, path, state)
            walk((*first.then_body, *rest), path & guard, state)
            walk((*first.else_body, *rest), path & Not(guard), state)
        elif isinstance(first, While):
            guard = evaluated(first.condition, first.invariant, {})
            walk(first.body, first.invariant & guard, {})
            walk(rest, first.invariant & Not(guard), {})
        elif isinstance(first, Call):
            callee = first.callee.program
            actuals = [evaluated(arg, path, state) for arg in first.args]
            value = App(first.callee.name, actuals, first.function)
            mapping = {id(param.var): arg for param, arg in zip(callee.params, actuals, strict=True)}
            mapping[id(callee.result.var)] = value
            guarantee = substitute_symbols(callee.ensures, mapping)
            walk(rest, path & guarantee, {**state, id(variables[first.target]): value})
        elif isinstance(first, Return):
            evaluated(first.value, path, state)

    walk(program.body, program.requires, {})
    return goals
