"""Conservative lowering of functional list and tuple-returning Python helpers."""
from __future__ import annotations

import ast
from dataclasses import dataclass
from types import SimpleNamespace

from logos._source_binding import _docstring, _read_binding
from logos.contracts import LogosContractError
from logos.define import Function
from logos.expr import Add, And, Div, Lit, Mul, Neg, Not, Or, Sub, Var
from logos.helpers import normalize_order
from logos.programs import Assign, Call, If, Program, ProgramVariable, Return, While
from logos.sequence import Seq, _Pair, _concat, _empty, _first, _pair, _second, _singleton, _slice, length, nth


@dataclass(frozen=True)
class _FunctionTerms:
    requires: object
    ensures: object
    loops: tuple = ()
    measure: object = None


def _lower_functional_source(path, entry, contracts):
    binding = _read_binding(path, entry)
    records = {item.qualified_name: item for item in binding.functions}
    declarations = {}
    pending = set()

    def fail(node, message):
        raise LogosContractError(f"{path}:{node.lineno}: {message}")

    def build(qualified):
        if qualified in declarations:
            if qualified in pending:
                fail(records[qualified].node, "mutual recursion is unsupported")
            return declarations[qualified]
        record = records[qualified]
        definition = record.node
        if qualified not in contracts:
            fail(definition, f"missing function contract for {qualified!r}")
        config = contracts[qualified]
        arguments = (*definition.args.posonlyargs, *definition.args.args)
        if not arguments or any(arg.annotation is not None and ast.unparse(arg.annotation) != "list[int]" for arg in arguments):
            fail(definition, "functional helpers require list arguments")
        param_names = [arg.arg for arg in arguments]
        for name in [*param_names, *(item.id for item in ast.walk(definition) if isinstance(item, ast.Name))]:
            if name.startswith("_logos_"):
                fail(definition, "prefix _logos_ is reserved for internal variables")
        params = tuple(ProgramVariable(name, Seq, Var(name, Seq)) for name in param_names)
        result_sort = int if qualified == entry else _Pair
        if definition.returns is not None and (result_sort is not int or ast.unparse(definition.returns) != "int"):
            fail(definition, "unsupported return annotation for a functional helper")
        result = ProgramVariable("_logos_result", result_sort, Var("_logos_result", result_sort))
        function = Function(qualified, [arg.var for arg in params], None, result_type=result_sort)
        handle = SimpleNamespace(name=qualified, function=function, result_sort=result_sort)
        declarations[qualified] = handle
        pending.add(qualified)
        for _, _, callee in record.calls:
            if not callee.startswith("builtins.") and callee != qualified:
                build(callee)
        lookup = {(line, col): callee for line, col, callee in record.calls}
        variables = {arg.name: arg.var for arg in params}
        locals_ = {}
        ghosts = []
        fresh = set()
        call_number = 0

        def target(name, sort, node):
            if name in param_names:
                fail(node, "list parameters cannot be reassigned")
            if name not in locals_:
                var = Var(name, sort)
                locals_[name] = ProgramVariable(name, sort, var)
                variables[name] = var
            elif locals_[name].sort is not sort:
                fail(node, "reassignment changes a local's sort")
            return locals_[name].var

        def expect(sort, wanted, node):
            if sort is not wanted:
                fail(node, f"expression requires {wanted!r}, got {sort!r}")

        def term(node):
            if isinstance(node, ast.Name) and node.id in variables:
                return variables[node.id], variables[node.id].type
            if isinstance(node, ast.Constant) and type(node.value) is int:
                return Lit(node.value), int
            if isinstance(node, ast.BinOp):
                operation = {ast.Add: Add, ast.Sub: Sub, ast.Mult: Mul, ast.FloorDiv: Div}.get(type(node.op))
                if operation:
                    left, left_sort = term(node.left)
                    right, right_sort = term(node.right)
                    expect(left_sort, int, node.left)
                    expect(right_sort, int, node.right)
                    return operation(left, right), int
            if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
                expression, sort = term(node.operand)
                expect(sort, int, node)
                return Neg(expression), int
            if isinstance(node, ast.Call) and lookup.get((node.lineno, node.col_offset)) == "builtins.len" and len(node.args) == 1:
                value, sort = term(node.args[0])
                expect(sort, Seq, node)
                return length(value), int
            if isinstance(node, ast.Subscript):
                seq, sort = term(node.value)
                expect(sort, Seq, node.value)
                if isinstance(node.slice, ast.Slice) and node.slice.step is None:
                    low, low_sort = (Lit(0), int) if node.slice.lower is None else term(node.slice.lower)
                    high, high_sort = (length(seq), int) if node.slice.upper is None else term(node.slice.upper)
                    expect(low_sort, int, node)
                    expect(high_sort, int, node)
                    return _slice(seq, low, high), Seq
                index, index_sort = term(node.slice)
                expect(index_sort, int, node)
                return nth(seq, index), int
            if isinstance(node, ast.Tuple) and len(node.elts) == 2:
                seq, seq_sort = term(node.elts[0])
                count, count_sort = term(node.elts[1])
                expect(seq_sort, Seq, node)
                expect(count_sort, int, node)
                return _pair(seq, count), _Pair
            fail(node, f"unsupported functional expression {type(node).__name__}")

        def condition(node):
            if isinstance(node, ast.BoolOp):
                operation = And if isinstance(node.op, ast.And) else Or
                result = condition(node.values[0])
                for value in node.values[1:]:
                    result = operation(result, condition(value))
                return result
            if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
                return Not(condition(node.operand))
            if isinstance(node, ast.Compare) and len(node.ops) == 1:
                left, left_sort = term(node.left)
                right, right_sort = term(node.comparators[0])
                expect(left_sort, int, node)
                expect(right_sort, int, node)
                operation = node.ops[0]
                if isinstance(operation, ast.Eq):
                    return left == right
                if isinstance(operation, ast.NotEq):
                    return Not(left == right)
                if isinstance(operation, ast.Lt):
                    return left < right
                if isinstance(operation, ast.LtE):
                    return left <= right
                if isinstance(operation, ast.Gt):
                    return right < left
                if isinstance(operation, ast.GtE):
                    return right <= left
            fail(node, "unsupported functional condition")

        def put(node, place, value, sort, *, fresh_definition=False):
            if not isinstance(place, ast.Name):
                fail(node, "assignment requires a named local")
            if place.id in fresh and not fresh_definition:
                fail(node, "a fresh output list cannot be rebound")
            var = target(place.id, sort, node)
            return Assign(var.name, value)

        def helper_call(node, place, expression):
            nonlocal call_number
            callee = declarations[lookup[(expression.lineno, expression.col_offset)]]
            arguments = []
            for arg in expression.args:
                if any(isinstance(item, ast.Name) and item.id in fresh for item in ast.walk(arg)):
                    fail(arg, "a fresh output list cannot escape into a helper call")
                value, sort = term(arg)
                expect(sort, Seq, arg)
                arguments.append(value)
            if len(arguments) != len(callee.function.params):
                fail(expression, "helper arity does not match the bound definition")
            call = f"call{call_number}"
            call_number += 1
            if (not isinstance(place, ast.Tuple) or len(place.elts) != 2 or
                    any(not isinstance(item, ast.Name) for item in place.elts) or
                    place.elts[0].id == place.elts[1].id or callee.result_sort is not _Pair):
                fail(node, "a helper call must unpack a sequence and a count into distinct locals")
            result_var = target(f"_logos_{call}", _Pair, node)
            return [Call(call, result_var.name, callee, callee.function, tuple(arguments), expression.lineno),
                    put(node, place.elts[0], _first(result_var), Seq),
                    put(node, place.elts[1], _second(result_var), int)]

        def emit_loop(node, guard, body, cursor=None, initialize=()):
            index = len(ghosts)
            if index >= len(config.loops):
                fail(node, "missing proof assertions for this loop")
            ghost_name = f"_logos_variant_{index}"
            ghosts.append(ProgramVariable(ghost_name, int, Var(ghost_name, int)))
            invariant, variant = config.loops[index](dict(variables), cursor)
            lowered = tuple(block(body, in_loop=True))
            if cursor is not None:
                lowered = (*initialize, *lowered, Assign(cursor.name, cursor + 1))
            return While(guard, lowered, normalize_order(invariant), normalize_order(variant))

        def block(statements, *, in_loop=False):
            lowered = []
            for index, node in enumerate(statements):
                if isinstance(node, ast.Assign) and len(node.targets) == 1:
                    place = node.targets[0]
                    value = node.value
                    b = lookup.get((value.lineno, value.col_offset))
                    if isinstance(value, ast.Call) and b is not None and not b.startswith("builtins."):
                        lowered.extend(helper_call(node, place, value))
                    elif isinstance(value, ast.List) and not value.elts and isinstance(place, ast.Name):
                        if in_loop or place.id in variables:
                            fail(node, "a fresh list needs one top-level initialization")
                        fresh.add(place.id)
                        lowered.append(put(node, place, _empty(), Seq, fresh_definition=True))
                    else:
                        rhs, sort = term(value)
                        if sort is not int:
                            fail(node, "list aliases are unsupported")
                        lowered.append(put(node, place, rhs, sort))
                elif isinstance(node, ast.AugAssign) and isinstance(node.target, ast.Name) and isinstance(node.op, ast.Add):
                    name = node.target.id
                    if name not in variables:
                        fail(node, "augmented assignment needs an initialized local")
                    left = variables[name]
                    right, right_sort = term(node.value)
                    if name in fresh:
                        expect(right_sort, Seq, node)
                        lowered.append(Assign(name, _concat(left, right)))
                    else:
                        expect(left.type, int, node)
                        expect(right_sort, int, node)
                        lowered.append(Assign(name, left + right))
                elif (isinstance(node, ast.Expr) and isinstance(node.value, ast.Call)
                      and isinstance(node.value.func, ast.Attribute)):
                    expression = node.value
                    receiver = expression.func.value
                    if (not isinstance(receiver, ast.Name) or receiver.id not in fresh
                            or len(expression.args) != 1):
                        fail(node, "list mutation requires a fresh named output and one operand")
                    value, sort = term(expression.args[0])
                    if expression.func.attr == "append":
                        expect(sort, int, node)
                        value = _singleton(value)
                    else:
                        expect(sort, Seq, node)
                    lowered.append(Assign(receiver.id, _concat(variables[receiver.id], value)))
                elif isinstance(node, ast.While) and not node.orelse:
                    lowered.append(emit_loop(node, condition(node.test), node.body))
                elif (isinstance(node, ast.For) and not node.orelse and isinstance(node.target, ast.Name)
                      and isinstance(node.iter, ast.Name) and node.iter.id in variables):
                    seq, sort = term(node.iter)
                    expect(sort, Seq, node.iter)
                    rebound = any(isinstance(item, ast.Name) and isinstance(item.ctx, ast.Store)
                                  and item.id in {node.iter.id, node.target.id}
                                  for statement in node.body for item in ast.walk(statement))
                    if node.iter.id in fresh or node.target.id in variables or rebound:
                        fail(node, "sequence iteration needs a read-only list and a stable element local")
                    cursor = target(f"_logos_cursor_{len(ghosts)}", int, node)
                    element = target(node.target.id, int, node)
                    lowered.append(Assign(cursor.name, Lit(0)))
                    initialize = (Assign(element.name, nth(seq, cursor)),)
                    lowered.append(emit_loop(node, cursor < length(seq), node.body, cursor, initialize))
                elif isinstance(node, ast.If):
                    guard = condition(node.test)
                    if (node.body and isinstance(node.body[-1], ast.Return) and not node.orelse
                            and index + 1 < len(statements)):
                        if in_loop:
                            fail(node, "early returns inside loops are unsupported")
                        lowered.append(If(guard, tuple(block(node.body)), tuple(block(statements[index + 1:]))))
                        break
                    lowered.append(If(guard, tuple(block(node.body, in_loop=in_loop)),
                                      tuple(block(node.orelse, in_loop=in_loop))))
                elif isinstance(node, ast.Return) and node.value is not None and not in_loop:
                    value, sort = term(node.value)
                    expect(sort, result_sort, node)
                    lowered.append(Return(value))
                elif not isinstance(node, (ast.FunctionDef, ast.Pass)) and not _docstring(node):
                    fail(node, f"unsupported functional statement {type(node).__name__}")
            return lowered

        body = tuple(block(definition.body))
        if len(ghosts) != len(config.loops):
            fail(definition, "supplied proof assertions for nonexistent loops")
        parameter_vars = tuple(arg.var for arg in params)
        handle.program = Program(
            qualified, function, params, result, tuple(locals_.values()),
            normalize_order(config.requires(*parameter_vars)),
            normalize_order(config.ensures(*parameter_vars, result.var)), body,
            ghosts=tuple(ghosts), loop_frames=True,
            measure=None if config.measure is None else config.measure(*parameter_vars),
        )
        pending.remove(qualified)
        return handle

    root = build(entry)
    return binding, root.program, tuple(handle.program for handle in declarations.values())
