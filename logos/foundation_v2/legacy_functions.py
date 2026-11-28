"""Bind opaque legacy functions and check transparent function bodies."""
from . import wire as w
from .translate import TranslationError, TypedTerm


def _recursor_step(value, identifier, fixed, depth=0):
    if isinstance(value, list):
        return [_recursor_step(item, identifier, fixed, depth) for item in value]
    if not isinstance(value, dict):
        return value
    tag = value["tag"]
    if tag == "app" and value["id"] == identifier:
        slots = [depth + 1, *range(depth + fixed + 1, depth + 1, -1)]
        expected = [{"tag": "bound", "index": index} for index in slots]
        if value["args"] != expected:
            raise TranslationError(f"recursor step calls {identifier!r} away from its predecessor")
        return {"tag": "bound", "index": depth}
    return {
        key: _recursor_step(item, identifier, fixed, depth + int(key == "body" and tag in {"forall", "exists"}))
        for key, item in value.items()
    }


def _normalize_recursor(entry):
    recursor = entry.get("recursor")
    if recursor is None:
        return entry
    step = _recursor_step(recursor["step"], entry["id"], len(entry["params"]) - 1)
    return {**entry, "recursor": {**recursor, "step": step}}


def _bind_functions(translator, entries, _scope):
    translator.legacy_functions = {}
    entries = [_normalize_recursor(entry) for entry in entries]
    translator.bundle = {**translator.bundle, "functions": entries}
    for index, entry in enumerate(entries):
        id_ = entry["id"]
        scope = translator._scope
        result, result_level = translator.sort(entry["result"], scope)
        parameters = [translator.sort(tag, scope) for tag in entry["params"]]
        domains = [domain for domain, _ in parameters]
        function_type = translator._close(result, domains, w.pi)
        if entry.get("recursor") is not None:
            handler = translator.recursor_handler
            if handler is None:
                raise TranslationError(f"no checked native recursor for {id_!r}")
            function, captures = handler(translator, entry, scope, parameters, (result, result_level))
        elif entry.get("body") is None:
            function_level = max([result_level, *(level for _, level in parameters)])
            translator._domains.append(function_type)
            translator._scope = scope.value(function_type, function_level, symbol=id_)
            function = None
            captures = ()
        else:
            local = scope
            for domain, level in parameters:
                local = local.value(domain, level)
            body = translator.term(entry["body"], local)
            captured_domains = [*translator._domains, *domains]
            name = f"legacy.function.{index}"
            while name in translator._axioms or name in translator._lemmas:
                name += "."
            function = translator.add(w.definition(
                name, translator._close(result, captured_domains, w.pi),
                translator._close(body.term, captured_domains, w.lam),
            ))
            captures = tuple(name for name, _ in scope.symbols)
        translator.legacy_functions[id_] = function, captures, domains, result, result_level


def _call(translator, node, scope):
    id_ = node["id"]
    if id_ not in getattr(translator, "legacy_functions", {}):
        raise TranslationError(f"unknown or forward legacy function {id_!r}")
    function, captures, domains, result, level = translator.legacy_functions[id_]
    if len(node["args"]) != len(domains):
        raise TranslationError(f"wrong argument count for legacy function {id_!r}")
    bindings = dict(scope.symbols)
    if function is None:
        function = scope.reference(bindings[id_]).term
    args = [scope.reference(bindings[name]).term for name in captures]
    args.extend(translator.term(arg, scope).term for arg in node["args"])
    return TypedTerm(w.app(function, *args), result, level)
