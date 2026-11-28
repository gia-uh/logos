"""Supplement the frozen program VCs with source execution safety."""
from __future__ import annotations

from dataclasses import fields
from typing import Mapping

from logos.expr import App, Div, Eq, Expr, Implies, Lit, Not, Nth
from logos.helpers import structural_eq, substitute_symbols
from logos.programs import Assign, Call, If, Program, Return, While
from logos.proofs import _close
from logos.sequence import length


def _subexpressions(expression: Expr):
    yield expression
    for field in fields(expression):
        value = getattr(expression, field.name)
        if isinstance(value, Expr):
            yield from _subexpressions(value)
        elif isinstance(value, (tuple, list)):
            for element in value:
                if isinstance(element, Expr):
                    yield from _subexpressions(element)


def _execution_conditions(program: Program, original: Mapping[str, Expr]) -> dict[str, Expr]:
    """Record definedness and call requirements on each actual source path."""
    goals = {}
    indices: dict[str, int] = {}
    variables = {item.name: item.var for item in (*program.params, *program.locals)}

    def obligation(kind, label, path, requirement):
        goal = _close(program, Implies(path, requirement))
        if any(structural_eq(goal, old) for old in (*original.values(), *goals.values())):
            return
        index = indices.get(kind, 0)
        indices[kind] = index + 1
        goals[f"{kind}{index}.{label}"] = goal

    def evaluated(expression, path, state):
        for node in _subexpressions(expression):
            if isinstance(node, Div):
                if not isinstance(node.right, Lit) or node.right.value == 0:
                    value = substitute_symbols(node.right, state)
                    obligation("division", "nonzero", path, Not(Eq(value, Lit(0))))
            elif isinstance(node, Nth):
                seq = substitute_symbols(node.seq, state)
                index = substitute_symbols(node.index, state)
                obligation("read_path", "bounds", path, (Lit(0) <= index) & (index < length(seq)))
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
            for required in callee.requires_clauses:
                obligation("call_path", f"requires.{required.name}", path,
                           substitute_symbols(required.expr, mapping))
            guarantee = substitute_symbols(callee.ensures, mapping)
            walk(rest, path & guarantee, {**state, id(variables[first.target]): value})
        elif isinstance(first, Return):
            evaluated(first.value, path, state)

    walk(program.body, program.requires, {})
    return goals
