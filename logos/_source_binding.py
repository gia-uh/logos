"""Statically bind an entry point and its reachable Python function definitions."""
from __future__ import annotations

import ast
import hashlib
from dataclasses import dataclass
from pathlib import Path

from logos.contracts import LogosContractError


_BUILTINS = frozenset({"len", "range", "int", "list"})
_ANNOTATIONS = frozenset({"int", "list[int]"})
_FORBIDDEN = (
    ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda, ast.Global, ast.Nonlocal,
    ast.Import, ast.ImportFrom, ast.Delete, ast.NamedExpr, ast.Match,
    ast.With, ast.AsyncWith, ast.Try, ast.TryStar, ast.ExceptHandler,
    ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp,
)


@dataclass(frozen=True)
class _FunctionSource:
    qualified_name: str
    node: ast.FunctionDef
    calls: tuple[tuple[int, int, str], ...]


@dataclass(frozen=True)
class _SourceBinding:
    digest: str
    entry: str
    functions: tuple[_FunctionSource, ...]

    def _canonical(self):
        return tuple(
            (fn.qualified_name, ast.dump(fn.node), fn.calls) for fn in self.functions
        )


def _docstring(node):
    return isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and type(node.value.value) is str


def _function_body(node):
    """Yield all nodes owned by one function, stopping at child definitions."""
    def visit(statement):
        yield statement
        if isinstance(statement, ast.FunctionDef):
            return
        for child in ast.iter_child_nodes(statement):
            yield from visit(child)

    for statement in node.body:
        yield from visit(statement)


def _read_binding(path: str | Path, entry: str) -> _SourceBinding:
    path = Path(path)
    source = path.read_bytes()

    def unsupported(node, detail):
        raise LogosContractError(f"{path}:{node.lineno}: {detail}")

    try:
        module = ast.parse(source, filename=str(path))
        # Parsing alone accepts some constructs Python rejects during compilation.
        compile(module, str(path), "exec", dont_inherit=True)
    except SyntaxError as error:
        raise LogosContractError(f"{path}:{error.lineno}: {error.msg}") from error

    def header(node, qualified):
        args = node.args
        if (node.decorator_list or getattr(node, "type_params", ()) or args.defaults or args.kwonlyargs
                or args.kwarg or args.vararg):
            unsupported(node, f"{qualified!r} needs undecorated positional parameters without defaults")
        arguments = (*args.posonlyargs, *args.args)
        for annotated in (*arguments, node):
            annotation = annotated.returns if isinstance(annotated, ast.FunctionDef) else annotated.annotation
            if annotation is not None and ast.unparse(annotation) not in _ANNOTATIONS:
                unsupported(annotated, "only int and list[int] annotations are supported")

        return arguments

    definitions = {}
    for index, statement in enumerate(module.body):
        if index == 0 and _docstring(statement):
            continue
        if not isinstance(statement, ast.FunctionDef):
            unsupported(statement, "the source module may only declare plain functions")
        if statement.name in _BUILTINS or statement.name in definitions:
            unsupported(statement, f"module name {statement.name!r} is rebound")
        header(statement, statement.name)
        definitions[statement.name] = statement
    if entry not in definitions:
        raise LogosContractError(f"{path}: no top-level function {entry!r}")

    seen = {}

    def resolve(node, qualified, parent=None):
        if qualified in seen:
            return
        arguments = header(node, qualified)

        direct = list(node.body)
        if direct and _docstring(direct[0]):
            direct.pop(0)
        children = {}
        for statement in direct:
            if not isinstance(statement, ast.FunctionDef):
                break
            if parent is not None or statement.name in children or statement.name in _BUILTINS:
                unsupported(statement, "nested helper must have a unique binding one level deep")
            header(statement, f"{qualified}.{statement.name}")
            children[statement.name] = statement

        owned = tuple(_function_body(node))
        locals_ = {arg.arg for arg in arguments}
        locals_.update(item.id for item in owned if isinstance(item, ast.Name) and isinstance(item.ctx, ast.Store))
        shadowed = locals_.intersection(children.keys() | _BUILTINS)
        if shadowed:
            unsupported(node, f"restricted names are rebound: {', '.join(sorted(shadowed))}")
        if parent is not None and node.name in locals_:
            unsupported(node, "the recursive helper binding is shadowed")

        calls = []
        dependencies = []
        callable_names = set()
        for item in owned:
            if isinstance(item, _FORBIDDEN):
                unsupported(item, f"unsupported Python node {type(item).__name__}")
            if isinstance(item, ast.FunctionDef) and children.get(item.name) is not item:
                unsupported(item, "a nested helper must be defined before executable statements")
            if not isinstance(item, ast.Call):
                continue
            if item.keywords or any(isinstance(arg, ast.Starred) for arg in item.args):
                unsupported(item, "calls require explicit positional arguments")
            if isinstance(item.func, ast.Attribute) and item.func.attr in {"append", "extend"}:
                continue
            if not isinstance(item.func, ast.Name):
                unsupported(item, "indirect calls are unsupported")
            name = item.func.id
            callable_names.add(id(item.func))
            if name in locals_:
                unsupported(item, f"cannot statically bind local callable {name!r}")
            if name in {"len", "range"}:
                calls.append((item.lineno, item.col_offset, f"builtins.{name}"))
            elif name in children:
                target = f"{qualified}.{name}"
                calls.append((item.lineno, item.col_offset, target))
                dependencies.append((children[name], target, qualified))
            elif parent is not None and name == node.name:
                calls.append((item.lineno, item.col_offset, qualified))
            elif name in definitions:
                if parent is not None:
                    unsupported(item, "a nested helper may call only itself and the permitted builtins")
                calls.append((item.lineno, item.col_offset, name))
                dependencies.append((definitions[name], name, None))
            else:
                unsupported(item, f"unbound call to {name!r}")
        for item in owned:
            if isinstance(item, ast.Name) and isinstance(item.ctx, ast.Load):
                if item.id not in locals_ and id(item) not in callable_names:
                    unsupported(item, f"free value {item.id!r} is not supported")
        seen[qualified] = _FunctionSource(qualified, node, tuple(calls))
        for dependency in dependencies:
            resolve(*dependency)

    resolve(definitions[entry], entry)
    return _SourceBinding(hashlib.sha256(source).hexdigest(), entry, tuple(seen.values()))
