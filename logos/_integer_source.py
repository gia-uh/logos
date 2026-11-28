"""Lower an integer-returning Python fragment to the checked program IR."""
from __future__ import annotations

import ast
from dataclasses import dataclass
from types import SimpleNamespace

from logos._source_binding import _docstring, _read_binding
from logos.contracts import LogosContractError, _condition, _term
from logos.define import Function
from logos.expr import Add, Lit, Mul, Sub, Var
from logos.helpers import normalize_order
from logos.programs import Assign, If, Program, ProgramVariable, Return, While
from logos.sequence import Seq


@dataclass(frozen=True)
class _LoopTerms:
    invariant: object
    variant: object


def _lower_integer_source(path, entry, requires, ensures, loops):
    binding = _read_binding(path, entry)
    (source, *dependencies) = binding.functions
    if dependencies:
        raise LogosContractError(f"{path}: the integer source fragment cannot call user helpers")
    node = source.node
    parameters = (*node.args.posonlyargs, *node.args.args)
    if len(parameters) != 1:
        raise LogosContractError(f"{path}: expected one sequence parameter")
    if parameters[0].annotation is not None and ast.unparse(parameters[0].annotation) != "list[int]":
        raise LogosContractError(f"{path}: the entry parameter must be a list of integers")
    if node.returns is not None and ast.unparse(node.returns) != "int":
        raise LogosContractError(f"{path}: the entry point must return an integer")
    name = parameters[0].arg
    parameter = ProgramVariable(name, Seq, Var(name, Seq))
    result = ProgramVariable("_return", int, Var("_return", int))
    locals_ = {}
    variables = {name: parameter.var}
    owned_names = {item.id for item in ast.walk(node) if isinstance(item, ast.Name)}
    if name == result.name or any(item.startswith("_logos_") for item in {*owned_names, name}):
        raise LogosContractError(f"{path}: prefix _logos_ is reserved for internal variables")
    indices = [item.target.id for item in ast.walk(node)
               if isinstance(item, ast.For) and isinstance(item.target, ast.Name)]
    if len(indices) != len(set(indices)):
        raise LogosContractError(f"{path}: range targets must be distinct within a function")
    ghosts = []
    loop_specs = tuple(loops)
    fn = SimpleNamespace(__name__=entry)

    def fail(item, message):
        raise LogosContractError(f"{path}:{item.lineno}: {message}")

    def local(item, target):
        if not isinstance(target, ast.Name) or target.id == name or target.id == result.name:
            fail(item, "assignments must target an integer local")
        return integer_local(target.id)

    def integer_local(key):
        if key not in locals_:
            locals_[key] = ProgramVariable(key, int, Var(key, int))
            variables[key] = locals_[key].var
        return variables[key]

    def check_indices(item, active_indices):
        for child in ast.walk(item):
            if isinstance(child, ast.Name) and child.id in indices and child.id not in active_indices:
                fail(child, "range indices are only available within their loop body")

    def term(item, active_indices):
        check_indices(item, active_indices)
        return _term(item, variables, fn, path)

    def condition(item, active_indices):
        check_indices(item, active_indices)
        return _condition(item, variables, fn, path, ordered=True)

    def sequence(statements, active_indices=()):
        lowered = []
        for statement in statements:
            if isinstance(statement, ast.Assign) and len(statement.targets) == 1:
                value = term(statement.value, active_indices)
                target = local(statement, statement.targets[0])
                if target.name in indices:
                    fail(statement, "loop indices cannot be reassigned")
                lowered.append(Assign(target.name, value))
            elif isinstance(statement, ast.AugAssign):
                target = local(statement, statement.target)
                if target.name in indices:
                    fail(statement, "loop indices cannot be reassigned")
                operation = {ast.Add: Add, ast.Sub: Sub, ast.Mult: Mul}.get(type(statement.op))
                if operation is None:
                    fail(statement, "unsupported augmented assignment")
                lowered.append(Assign(target.name, operation(target, term(statement.value, active_indices))))
            elif isinstance(statement, ast.If):
                lowered.append(If(condition(statement.test, active_indices), sequence(statement.body, active_indices),
                                  sequence(statement.orelse, active_indices)))
            elif isinstance(statement, ast.Return) and statement.value is not None:
                lowered.append(Return(term(statement.value, active_indices)))
            elif isinstance(statement, ast.For):
                lowered.extend(range_loop(statement, active_indices))
            elif not isinstance(statement, ast.Pass) and not _docstring(statement):
                fail(statement, f"unsupported statement {type(statement).__name__}")
        return tuple(lowered)

    def range_loop(statement, active_indices):
        call = statement.iter
        if (statement.orelse or not isinstance(call, ast.Call) or not isinstance(call.func, ast.Name)
                or call.func.id != "range" or len(call.args) not in {1, 2}):
            fail(statement, "only range(stop) and range(start, stop) loops are supported")
        limits = [term(argument, active_indices) for argument in call.args]
        start, stop = (Lit(0), limits[0]) if len(limits) == 1 else limits
        target = local(statement, statement.target)
        if target.name in active_indices:
            fail(statement, "nested loops must have distinct indices")
        index = len(ghosts)
        if index >= len(loop_specs):
            fail(statement, "missing proof annotations for this loop")
        ghost_name = f"_logos_old_{index}"
        ghosts.append(ProgramVariable(ghost_name, int, Var(ghost_name, int)))
        first = integer_local(f"_logos_start_{index}")
        limit = integer_local(f"_logos_stop_{index}")
        invariant = normalize_order(loop_specs[index].invariant({**variables}, target, first, limit, active_indices))
        variant = loop_specs[index].variant({**variables}, target, first, limit, active_indices)
        body = sequence(statement.body, (*active_indices, target.name))
        step = Assign(target.name, target + 1)
        return (
            Assign(first.name, start), Assign(limit.name, stop), Assign(target.name, first),
            While(target < limit, (*body, step), invariant, variant),
        )

    body = sequence(node.body)
    if len(ghosts) != len(loop_specs):
        raise LogosContractError(f"{path}: supplied proof annotations for nonexistent loops")
    return binding, Program(
        name=entry, function=Function(entry, [parameter.var], None, result_type=int),
        params=(parameter,), result=result, locals=tuple(locals_.values()),
        requires=normalize_order(requires(parameter.var)),
        ensures=normalize_order(ensures(parameter.var, result.var)),
        body=body, ghosts=tuple(ghosts), loop_frames=True,
    )
