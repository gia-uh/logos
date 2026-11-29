"""Translate legacy arithmetic and sequence evidence through the checked prelude."""
from functools import cache
from importlib import import_module
import json
import re

from . import wire as w
from .legacy_functions import _bind_functions, _call
from .legacy_least import least_handler
from .legacy_pairs import _pair_sort, _pair_value
from .legacy_sequence import _SEQUENCE_LAW_ARITY, _sequence_law
from .translate import LegacyTranslator, Proof, TranslationError, TypedTerm, _decimal, _globals, _spine


_OPERATIONS = {
    **{tag: (f"Int.{tag}", "int", ("left", "right")) for tag in ("add", "sub", "mul", "div")},
    **{tag: (f"Int.{tag}", "prop", ("left", "right")) for tag in ("le", "lt")},
    "neg": ("Int.neg", "int", ("operand",)),
    "len": ("Seq.len", "int", ("seq",)),
    "nth": ("Seq.nth", "int", ("seq", "index")),
    "sorted": ("Seq.sorted", "prop", ("seq",)),
}


@cache
def _registry():
    from .arithmetic import _arithmetic_declarations
    from .arithmetic_equality import _equality_declarations
    from .arithmetic_order import _logic_order_declarations, _order_declarations
    from .arithmetic_order_dual import _zero_order_declarations
    from .arithmetic_induction import _signed_induction_declarations
    from . import sequence
    from .sequence import _sequence_declarations, _sequence_equality_declarations

    from .arithmetic_division import _division_declarations
    from .arithmetic_multiplication import _multiplication_declarations

    declarations = (
        _arithmetic_declarations() + _order_declarations() + _sequence_declarations()
        + _logic_order_declarations() + _equality_declarations() + _sequence_equality_declarations()
        + _zero_order_declarations() + _signed_induction_declarations()
        + _division_declarations() + _multiplication_declarations()
    )
    singleton_concat = getattr(sequence, "_sequence_singleton_concat_length_declarations", None)
    if singleton_concat is not None:
        declarations += singleton_concat()
        from .arithmetic_step import _step_declarations

        declarations += _step_declarations() + sequence._sequence_step_declarations()
        declarations += sequence._sequence_concat_boundary_declarations()

    try:
        from .sequence_structural_laws import _sequence_structural_law_declarations
    except ModuleNotFoundError as error:
        if error.name != f"{__package__}.sequence_structural_laws":
            raise
    else:
        from .arithmetic_addition import _addition_declarations

        declarations += _addition_declarations() + _sequence_structural_law_declarations()

    from .arithmetic_computational_signed import (
        _declarations as _signed_order_declarations,
    )

    declarations += _signed_order_declarations()

    try:
        from .program_recursion import _recursion_declarations
    except ModuleNotFoundError as error:
        if error.name != f"{__package__}.program_recursion":
            raise
        return declarations
    return declarations + _recursion_declarations()


def _import_program_recursion():
    module = f"{__package__}.program_recursion_translation"
    try:
        return import_module(module)
    except ModuleNotFoundError as error:
        if error.name != module:
            raise
        raise TranslationError("no checked native recursor provider") from error


def _bind_program_recursor(translator, entry, scope, parameters, result):
    provider = _import_program_recursion()
    return provider._bind_recursor(translator, entry, scope, parameters, result)


def _recursor_equation(translator, node, scope):
    provider = _import_program_recursion()
    return provider._equation(translator, node, scope)


def _prepare_logic(translator, reference):
    _, name, *parts = reference.split(".")
    widths = {"False": 0, "True": 0, "Eq": 1, "And": 2, "Or": 2, "Exists": 2,
              "Not": 1, "Implies": 2}
    if name not in widths:
        return
    width = widths[name]
    levels = tuple(map(int, parts[:width]))
    match name:
        case "False":
            family = translator.logic.false()
        case "True":
            family = translator.logic.unit()
        case "Eq":
            family = translator.logic.equality(*levels)
        case "And" | "Or":
            family = translator.logic.pair(*levels, sum_=name == "Or")
        case "Exists":
            family = translator.logic.exists(*levels)
        case "Not":
            translator._arrow(w.var(0), levels[0])
            return
        case "Implies":
            translator._arrow(w.var(0), levels[0], w.var(0), levels[1])
            return
    if parts[width:width + 1] == ["elim"]:
        translator.logic.eliminate(family, int(parts[width + 1]))


def require(translator, name):
    translator.provider_roots.add(name)
    if name in translator.required_math_names:
        return w.global_(name)
    try:
        from .arithmetic import _required_declarations
        declarations = _required_declarations(translator.math_registry(), (name,))
    except ModuleNotFoundError as error:
        if error.name != f"{__package__}.arithmetic":
            raise
        raise TranslationError(f"native arithmetic provider required for {name!r}") from error
    members = {declaration["id"] for declaration in declarations}
    for declaration in declarations:
        members.update(member["id"] for member in declaration.get("constructors", ()))
        members.update(member["id"] for member in declaration.get("eliminators", ()))
    if name not in members:
        raise TranslationError(f"no checked native declaration for {name!r}")
    shared = {name for name in _globals(declarations) - members if name.startswith("logic.")}
    for reference in sorted(shared):
        _prepare_logic(translator, reference)
    for declaration in declarations:
        translator.add(declaration)
    translator.required_math_names.update(members)
    return w.global_(name)


def _sort(translator, name, _scope):
    return require(translator, {"int": "Int", "seq": "Seq"}[name]), 0


def _literal(translator, node, scope):
    domain, level = translator.sort("int", scope)
    from .arithmetic import _int_literal

    return TypedTerm(_int_literal(_decimal(node["value"])), domain, level)


def _operation(translator, node, scope):
    name, result, keys = _OPERATIONS[node["tag"]]
    domain, level = translator.sort(result, scope)
    args = [translator.term(node[key], scope).term for key in keys]
    return TypedTerm(w.app(require(translator, name), *args), domain, level)


_MAX_CONVERSION_DEPTH = 160
_MAX_INTEGER_BITS = 65_536
_GROUND_INTEGER_FUEL = 200_000


def _bounded_integer(value):
    if value.bit_length() > _MAX_INTEGER_BITS:
        raise TranslationError("integer conversion exceeds resource limit")
    return value


def _exact_power(base, exponent):
    """Compute a checked closed power with the legacy exact-integer budget."""
    value = 1
    while exponent:
        if exponent % 2:
            value = _bounded_integer(value * base)
        exponent //= 2
        if exponent:
            base = _bounded_integer(base * base)
    return _bounded_integer(value)


def _ground_integer(node, depth=0, fuel=None):
    """Evaluate closed integer syntax; None means the term stays open."""
    if fuel is None:
        fuel = [_GROUND_INTEGER_FUEL]
    if depth > _MAX_CONVERSION_DEPTH or fuel[0] == 0:
        raise TranslationError("integer conversion exceeds resource limit")
    fuel[0] -= 1
    match node["tag"]:
        case "int":
            return _bounded_integer(_decimal(node["value"]))
        case "neg":
            operand = _ground_integer(node["operand"], depth + 1, fuel)
            return None if operand is None else _bounded_integer(-operand)
        case "add" | "sub" | "mul":
            left = _ground_integer(node["left"], depth + 1, fuel)
            if left is None:
                return None
            right = _ground_integer(node["right"], depth + 1, fuel)
            if right is None:
                return None
            if node["tag"] == "add":
                value = left + right
            elif node["tag"] == "sub":
                value = left - right
            else:
                value = left * right
            return _bounded_integer(value)
        case "pow":
            exponent = node["exponent"]
            if type(exponent) is not int or not 0 <= exponent < 2**32:
                raise TranslationError("invalid unsigned legacy integer")
            if exponent == 0:
                return 1
            base = _ground_integer(node["base"], depth + 1, fuel)
            return None if base is None else _exact_power(base, exponent)
        case _:
            return None


def _power_bits(base, exponent):
    """Upper bound on the result width, checked before expanding a closed power."""
    if abs(base) <= 1:
        return 1
    return exponent * (abs(base).bit_length() - 1) + 1


def _squared_power(translator, base, exponent):
    """Build the same product as the repeated-product rule through squaring.

    The term is still a product of exactly ``exponent`` copies of ``base``;
    only the association changes, so the native conversion computes the same
    integer while keeping the wire term compact and the source base visible.
    """
    mul = require(translator, "Int.mul")
    result = power = base
    remaining = exponent - 1
    while remaining:
        if remaining & 1:
            result = w.app(mul, result, power)
        remaining >>= 1
        if remaining:
            power = w.app(mul, power, power)
    return result


def _power(translator, node, scope):
    """Elaborate legacy power as a checked product of the source base.

    The target always keeps the source base term.  Small exponents use the
    documented left-associated repeated product; closed bases with larger
    exponents use the same product tree through squaring, because the exact
    integer is never substituted for the power expression in the target.
    """
    from .arithmetic import _int_literal

    domain, level = translator.sort("int", scope)
    exponent = node["exponent"]
    if type(exponent) is not int or not 0 <= exponent < 2**32:
        raise TranslationError("invalid unsigned legacy integer")
    if exponent == 0:
        return TypedTerm(_int_literal(1), domain, level)
    base = translator.term(node["base"], scope)
    if base.type != domain:
        raise TranslationError("legacy power base must be an integer")
    closed = _ground_integer(node["base"])
    if closed is not None and _power_bits(closed, exponent) > _MAX_INTEGER_BITS:
        raise TranslationError("integer conversion exceeds resource limit")
    if exponent > _MAX_CONVERSION_DEPTH:
        if closed is None:
            raise TranslationError("power conversion exceeds resource limit")
        return TypedTerm(_squared_power(translator, base.term, exponent), domain, level)
    product = _int_literal(1)
    mul = require(translator, "Int.mul")
    for _ in range(exponent):
        product = w.app(mul, product, base.term)
    return TypedTerm(product, domain, level)


def _value(translator, node, scope):
    if node["op"] in {"pair", "first", "second"}:
        return _pair_value(translator, node, scope)
    name = {"empty": "nil", "singleton": "singleton", "concat": "concat", "slice": "slice"}.get(node["op"])
    if name is None:
        raise TranslationError(f"unsupported legacy term value/{node['op']}")
    args = [translator.term(arg, scope).term for arg in node["args"]]
    domain, level = translator.sort("seq", scope)
    return TypedTerm(w.app(require(translator, f"Seq.{name}"), *args), domain, level)


@cache
def _law_schema(name):
    from logos.core_laws import LAWS
    from logos.expr import Lit, Var
    from logos.kernel import Refl
    from logos.portable import artifact_bytes
    from logos.sequence import Seq

    if name not in LAWS:
        raise TranslationError(f"unsupported legacy evidence core_law/{name}")
    sorts, schema = LAWS[name]
    formals = tuple(Var(f"argument{i}", {"int": int, "seq": Seq}[sort])
                    for i, sort in enumerate(sorts))
    encoded = json.loads(artifact_bytes("schema", schema(*formals), formals, Refl(Lit(0))))
    return encoded["target"], encoded["declarations"]


_CANONICAL_DIGIT = {f"Digit.{value}": value for value in range(8)}
_CANONICAL_POSITIVE = {f"Positive.last{value}": value for value in range(1, 8)}


def _canonical_digit(term):
    head, arguments = _spine(term)
    if head["tag"] != "global" or arguments:
        return None
    return _CANONICAL_DIGIT.get(head["id"])


def _canonical_positive(term):
    head, arguments = _spine(term)
    if head["tag"] != "global":
        return None
    name = head["id"]
    if name in _CANONICAL_POSITIVE and not arguments:
        return _CANONICAL_POSITIVE[name]
    if name == "Positive.more" and len(arguments) == 2:
        low = _canonical_digit(arguments[0])
        high = _canonical_positive(arguments[1])
        if low is None or high is None:
            return None
        return _bounded_integer(high * 8 + low)
    return None


def _canonical_magnitude(term):
    head, arguments = _spine(term)
    if head["tag"] != "global":
        return None
    if head["id"] == "Magnitude.zero" and not arguments:
        return 0
    if head["id"] == "Magnitude.positive" and len(arguments) == 1:
        return _canonical_positive(arguments[0])
    return None


def _closed_integer(term):
    """The integer a closed canonical Int term denotes; None means it is open.

    Only the constructors and operations with an exact arithmetic reading are
    accepted.  The native checker still performs the definitional conversion.
    """
    head, arguments = _spine(term)
    if head["tag"] != "global":
        return None
    name = head["id"]
    if name == "Int.nonneg" and len(arguments) == 1:
        return _canonical_magnitude(arguments[0])
    if name == "Int.negSucc" and len(arguments) == 1:
        magnitude = _canonical_magnitude(arguments[0])
        return None if magnitude is None else -magnitude - 1
    if name == "Int.neg" and len(arguments) == 1:
        value = _closed_integer(arguments[0])
        return None if value is None else _bounded_integer(-value)
    if name in {"Int.add", "Int.sub", "Int.mul"} and len(arguments) == 2:
        left = _closed_integer(arguments[0])
        if left is None:
            return None
        right = _closed_integer(arguments[1])
        if right is None:
            return None
        if name == "Int.add":
            return _bounded_integer(left + right)
        if name == "Int.sub":
            return _bounded_integer(left - right)
        return _bounded_integer(left * right)
    return None


def _closed_equality(translator, name, formals, translated, claim, level, scope):
    """Prove a closed arithmetic law by reflexivity on its canonical value.

    None leaves the application to the checked universal provider, so an open
    instance is never reported proved by computation alone.
    """
    head, arguments = _spine(claim)
    if head["tag"] != "global" or head["id"] != f"logic.Eq.{level}" or len(arguments) != 3:
        return None
    domain, left, right = arguments
    if domain != w.global_("Int"):
        return None
    integer, _ = translator.sort("int", scope)
    for formal, argument in zip(formals, translated, strict=True):
        if formal["sort"] != "int" or argument.type != integer:
            raise TranslationError(f"core law {name!r} expects an int argument")
    left_value = _closed_integer(left)
    if left_value is None:
        return None
    right_value = _closed_integer(right)
    if right_value is None or right_value != left_value:
        return None
    from .arithmetic import _int_literal

    witness = TypedTerm(_int_literal(left_value), integer, 0)
    return Proof(translator._refl(witness), claim, level)


def _diagonal_le_total(translator, name, formals, translated, claim, level, scope):
    """Elaborate ``le_total(x, x)`` through the checked ``le_refl`` theorem.

    Only structurally identical, well-typed integer operands take this route.
    The result is the actual disjunction built with ``Or.left``; the caller
    still elaborates the rest of the original proof.
    """
    if name != "le_total" or len(formals) != 2 or len(translated) != 2:
        return None
    if any(formal["sort"] != "int" for formal in formals):
        return None
    integer, _ = translator.sort("int", scope)
    left, right = translated
    if left.type != integer or right.type != integer or left.term != right.term:
        return None
    head, arguments = _spine(claim)
    parts = head["id"].split(".") if head["tag"] == "global" else ()
    if parts[:2] != ["logic", "Or"] or len(parts) != 4 or len(arguments) != 2:
        return None
    try:
        left_level, right_level = int(parts[2]), int(parts[3])
    except ValueError:
        return None
    if arguments[0] != arguments[1]:
        return None
    relation, values = _spine(arguments[0])
    if relation != w.global_("Int.le") or len(values) != 2 or values[0] != values[1]:
        return None
    if values[0] != left.term:
        return None
    provider = require(translator, "le_refl")
    if translator.declarations["le_refl"]["kind"] != "theorem":
        raise TranslationError("no checked native theorem for legacy law 'le_refl'")
    family = translator.logic.pair(left_level, right_level, sum_=True)
    if w.app(family, arguments[0], arguments[1]) != claim:
        return None
    reflexive = w.app(provider, left.term)
    term = w.app(translator.logic.constructor(family, "left"),
                 arguments[0], arguments[1], reflexive)
    return Proof(term, claim, level)


def _law(translator, node, scope):
    name = node["id"]
    if name in {"seq_empty_len", "seq_singleton_len", "seq_singleton_at"}:
        return _sequence_equality(translator, node, scope)
    if name in _SEQUENCE_LAW_ARITY:
        return _sequence_law(translator, node, scope, require)
    syntax, formals = _law_schema(name)
    translated = [translator.term(argument, scope) for argument in node["args"]]
    arguments = [argument.term for argument in translated]
    if len(arguments) != len(formals):
        raise TranslationError(f"wrong argument count for legacy law {name!r}")
    local = scope
    for formal in formals:
        domain, level = translator.sort(formal["sort"], local)
        local = local.value(domain, level, symbol=formal["id"])
    claim, level = translator.formula(syntax, local)
    for index in range(len(arguments) - 1, -1, -1):
        claim = w.instantiate(claim, w.lift(arguments[index], index))
    closed = _closed_equality(translator, name, formals, translated, claim, level, scope)
    if closed is not None:
        return closed
    diagonal = _diagonal_le_total(translator, name, formals, translated,
                                  claim, level, scope)
    if diagonal is not None:
        return diagonal
    # The archived adapt loop divides by the ground divisor 35.  The checked
    # provider is universal in the dividend and fixed at that literal divisor
    # (see arithmetic_division_lt); any other divisor still needs a provider.
    if name == "div_lt" and _literal_value(node["args"][1]) == 35:
        head = require(translator, "div_lt_35")
        return Proof(w.app(head, arguments[0]), claim, level)
    provider_name = name
    if name == "not_lt_le" and _is_zero(node["args"][1]):
        provider_name = "not_lt_zero_le"
        arguments = arguments[:1]
    head = require(translator, provider_name)
    if translator.declarations[provider_name]["kind"] != "theorem":
        raise TranslationError(f"no checked native theorem for legacy law {name!r}")
    return Proof(w.app(head, *arguments), claim, level)


def _sequence_equality(translator, node, scope):
    name = node["id"]
    args = [translator.term(argument, scope).term for argument in node["args"]]
    arity = int(name != "seq_empty_len")
    if len(args) != arity:
        raise TranslationError(f"wrong argument count for legacy unit-sequence law {name!r}")
    head = require(translator, name)
    claim = translator.declarations[name]["type"]
    if args:
        claim = w.instantiate(claim["body"], args[0])
    return Proof(w.app(head, *args), claim, 0)


def _is_zero(node):
    return node["tag"] == "int" and _decimal(node["value"]) == 0


def _literal_value(node):
    return _decimal(node["value"]) if node.get("tag") == "int" else None


def _signed_induction(translator, node, scope):
    integer, _ = translator.sort("int", scope)
    bound = translator.term(node["bound"], scope).term
    at_zero = _is_zero(node["bound"])
    predicate, level = translator.formula(node["predicate"], scope.value(integer, 0))
    if at_zero and level == 0:
        induction = require(translator, "Int.inductFromZero")
        parameters = ()
    else:
        name = "Int.inductFrom" if level == 0 else f"Int.inductFrom.{level}"
        induction = require(translator, name)
        parameters = (bound,)
    if at_zero:
        to_le = require(translator, "not_lt_zero_le")
        to_not_lt = require(translator, "zero_le_not_lt")
        lower_argument = False
    else:
        literal = _decimal(node["bound"]["value"]) if node["bound"]["tag"] == "int" else None
        specialized = {1: "Int.le1OfNoLt", 2: "Int.le2OfNoLt"}.get(literal)
        lower_argument = specialized is None or not any(
            d["id"] == specialized for d in translator.math_registry()
        )
        to_le = require(translator, "not_lt_le" if lower_argument else specialized)
        to_not_lt = require(translator, "le_not_lt")
    base = translator.proof(node["base"], scope)
    step = translator.proof(node["step"], scope)
    step_type = translator._unfold_function_type(step.type)
    if step_type["tag"] != "pi" or step_type["domain"] != integer:
        raise TranslationError("signed induction step must universally quantify an integer")
    le = w.app(require(translator, "Int.le"), w.lift(bound), w.var(0))
    lt = w.app(require(translator, "Int.lt"), w.var(0), w.lift(bound))
    not_lt = translator._arrow(lt, 0)
    lower, i, proof = w.lift(bound, 2), w.var(1), w.var(0)
    step_evidence = w.app(to_not_lt, i, proof) if at_zero else w.app(to_not_lt, lower, i, proof)
    conclusion_evidence = w.app(to_le, i, lower, proof) if lower_argument else w.app(to_le, i, proof)
    step_at_i = w.app(w.lift(step.term, 2), i, step_evidence)
    adapted_step = w.lam(integer, w.lam(le, step_at_i))
    checked = w.app(induction, *parameters, w.lam(integer, predicate), base.term, adapted_step)
    conclusion = w.app(w.lift(checked, 2), i, conclusion_evidence)
    return Proof(w.lam(integer, w.lam(not_lt, conclusion)),
                 w.pi(integer, translator._arrow(not_lt, 0, predicate, level)), level)


def _linear(translator, node, scope):
    goal = node["conclusion"]
    coefficients = node["terms"]
    if not coefficients:
        return _ground_order(translator, goal, scope)
    signs = []
    for term in coefficients:
        coefficient = term["coefficient"]
        if len(coefficient) > 2000:
            raise TranslationError("linear coefficient exceeds resource limit")
        if not re.fullmatch(r"[+-]?[0-9]+(?:/[+-]?[0-9]+)?", coefficient):
            raise TranslationError("invalid legacy linear coefficient")
        numerator, _, denominator = coefficient.partition("/")
        n, d = int(numerator), int(denominator or "1")
        if not n or abs(n) != abs(d):
            raise TranslationError("no checked native linear combination for this coefficient")
        signs.append(1 if n == d else -1)
    premises = [translator.proof({"tag": "hyp_ref", "binder": term["binder"]}, scope)
                for term in coefficients]
    if goal["tag"] == "le" and len(premises) == 1:
        head, _ = _spine(premises[0].type)
        if head == w.global_("logic.Eq.0"):
            return _linear_equality(translator, goal, scope, premises[0], signs[0])
    if -1 in signs:
        raise TranslationError("negative linear coefficients require checked equality evidence")
    if goal["tag"] == "false":
        contradiction = _linear_positive_contradiction(translator, premises, scope)
        if contradiction is not None:
            return contradiction
        return _order_contradiction(translator, premises, scope)
    if goal["tag"] not in {"le", "lt"}:
        raise TranslationError("no checked native linear combination for this judgment")
    claim, level = translator.formula(goal, scope)
    if goal["tag"] == "lt":
        weakened = _linear_literal_weaken(translator, goal, scope, coefficients,
                                          premises, claim, level)
        if weakened is not None:
            return weakened
        positive = _linear_positive(translator, goal, scope, coefficients, premises, claim, level)
        if positive is not None:
            return positive
    combined = _linear_addition(translator, goal, scope, coefficients, premises, claim, level)
    if combined is not None:
        return combined
    if len(premises) > 1:
        return _order_chain(translator, premises, claim, level)
    proof, = premises
    if proof.type == claim:
        return proof
    normal_claim = _normalize_linear_constants(goal, claim)
    if proof.type == normal_claim:
        return Proof(proof.term, claim, level)
    head, arguments = _spine(translator._unfold_function_type(proof.type))
    if (goal["tag"] == "le" and head == w.global_("Int.lt")
            and arguments == _spine(claim)[1]):
        return Proof(w.app(require(translator, "lt_to_le"), *arguments, proof.term), claim, level)
    left, right = goal["left"], goal["right"]
    successor = {"tag": "add", "left": left, "right": {"tag": "int", "value": "1"}}
    if goal["tag"] == "lt":
        return _linear_step(translator, goal, scope, coefficients[0]["binder"],
                            {**goal, "left": successor}, "path_predecessor_lt", left, right)
    le = w.global_("Int.le")
    if head == le and len(arguments) == 2 and translator.declarations["Int.le"]["kind"] == "inductive":
        _, (a, b) = _spine(claim)
        after, upper = arguments
        addition, addends = _spine(after)
        if (upper == b and addition == w.global_("Int.add") and len(addends) == 2
                and addends[0] == a and _wire_integer(addends[1]) == 1):
            successor_proof = w.app(require(translator, "Int.lt.next"), a)
            strict = w.app(require(translator, "lt_le_trans"), a, after, b, successor_proof, proof.term)
            body = w.app(require(translator, "Int.le.strict"), a, b, strict)
            return Proof(body, claim, level)
    if goal["tag"] == "le" and _is_zero(goal["left"]) and goal["right"]["tag"] == "add":
        successor = goal["right"]
        one = successor["right"]
        if one["tag"] == "int" and _decimal(one["value"]) == 1:
            arg = successor["left"]
            return _linear_step(translator, goal, scope, coefficients[0]["binder"],
                                {**goal, "right": arg}, "zero_le_add_one", arg)
    raise TranslationError("no checked native linear combination for this judgment")


_NONNEGATIVE_COEFFICIENT = {"1", "+1", "1/1", "+1/1"}


def _linear_addition(translator, goal, scope, coefficients, premises, claim, level):
    """Prove ``0 <= x + y`` through the checked ``add_nonneg`` provider.

    ``Int.add`` classifies only its right addend, so the cited premises must be
    the non-negativity of the exact wire operands, in either citation order.
    An operand the evidence does not cite is accepted only when it is a ground
    literal the kernel itself proves non-negative.  Anything else, including a
    negative coefficient, an unrelated binder, a negative slack or a different
    target, leaves the node to the remaining linear paths.
    """
    if goal.get("tag") != "le" or not _is_zero(goal["left"]):
        return None
    addition = goal["right"]
    if addition.get("tag") != "add" or len(coefficients) > 2:
        return None
    if any(term.get("coefficient") not in _NONNEGATIVE_COEFFICIENT for term in coefficients):
        return None
    integer, _ = translator.sort("int", scope)
    operands = [translator.term(addition[key], scope) for key in ("left", "right")]
    if any(operand.type != integer for operand in operands):
        return None
    zero = translator.term({"tag": "int", "value": "0"}, scope).term
    le = require(translator, "Int.le")
    cited = []
    for premise in premises:
        try:
            kind, lower, upper = _comparison(translator, premise.type)
        except TranslationError:
            return None
        if kind != "le" or lower != zero or upper not in [operand.term for operand in operands]:
            return None
        cited.append((upper, premise))
    coverage = []
    for operand in operands:
        matches = [premise for upper, premise in cited if upper == operand.term]
        if matches:
            coverage.append(("cited", matches[0]))
            continue
        value = _wire_integer(operand.term)
        if value is None or value < 0:
            return None
        coverage.append(("ground", operand.term))
    evidence = []
    for kind, item in coverage:
        if kind == "ground":
            ground = _literal_order_proof(translator, zero, item, False)
            if ground is None:
                return None
            evidence.append(Proof(ground, w.app(le, zero, item), 0))
        else:
            evidence.append(item)
    target = w.app(
        le, zero,
        w.app(require(translator, "Int.add"), operands[0].term, operands[1].term),
    )
    if claim != target:
        return None
    body = w.app(
        require(translator, "add_nonneg"),
        operands[0].term, operands[1].term, evidence[0].term, evidence[1].term,
    )
    return Proof(body, claim, level)


def _ensure_positive_addend(translator, value):
    """Install the checked ``0 < a + value`` theorem for one ground literal."""
    from .arithmetic_addition import _positive_addend_declarations

    declarations = _positive_addend_declarations(value)
    referenced = set()
    for declaration in declarations:
        referenced.update(_globals(declaration))
    for name in sorted(referenced):
        try:
            require(translator, name)
        except TranslationError:
            pass
    for declaration in declarations:
        translator.add(declaration)
    return declarations[-1]["id"]


def _linear_literal_weaken(translator, goal, scope, coefficients, premises, claim, level):
    """Prove ``0 < x`` from one strict premise ``k < x`` with a positive ground ``k``.

    This is the weakening the archived adapt proof actually uses at the loop
    guard (``455 < delta`` implies ``0 < delta``).  It cites exactly one
    unit-coefficient premise and keeps the premise's own strict comparison; the
    lower bound ``0 < k`` is checked as a closed literal comparison.
    """
    if len(coefficients) != 1 or len(premises) != 1:
        return None
    if coefficients[0].get("coefficient") not in _NONNEGATIVE_COEFFICIENT:
        return None
    if not _is_zero(goal.get("left", {})):
        return None
    try:
        kind, lower, upper = _comparison(translator, premises[0].type)
    except TranslationError:
        return None
    if kind != "lt":
        return None
    integer, _ = translator.sort("int", scope)
    target = translator.term(goal["right"], scope)
    if target.type != integer or upper != target.term:
        return None
    value = _wire_integer(lower)
    if value is None or value <= 0:
        return None
    zero = translator.term({"tag": "int", "value": "0"}, scope).term
    if _literal_order_proof(translator, zero, lower, True) is None:
        return None
    provider = _ensure_literal_weaken(translator, value)
    body = w.app(w.global_(provider), target.term, premises[0].term)
    return Proof(body, claim, level)


def _ensure_literal_weaken(translator, value):
    """Install the structural ``k < a -> 0 < a`` theorem for one ground literal."""
    from .arithmetic_order import _literal_lt_weaken_declarations

    declarations = _literal_lt_weaken_declarations(value)
    referenced = set()
    for declaration in declarations:
        referenced.update(_globals(declaration))
    for name in sorted(referenced):
        try:
            require(translator, name)
        except TranslationError:
            pass
    for declaration in declarations:
        translator.add(declaration)
    return declarations[-1]["id"]


def _linear_positive(translator, goal, scope, coefficients, premises, claim, level):
    """Prove ``0 < x + k`` from ``0 <= x`` for a positive ground literal ``k``."""
    if len(coefficients) != 1 or len(premises) != 1:
        return None
    if coefficients[0].get("coefficient") not in _NONNEGATIVE_COEFFICIENT:
        return None
    if not _is_zero(goal.get("left", {})):
        return None
    addition = goal.get("right", {})
    if addition.get("tag") != "add":
        return None
    integer, _ = translator.sort("int", scope)
    zero = translator.term({"tag": "int", "value": "0"}, scope).term
    right = translator.term(addition["right"], scope)
    value = _wire_integer(right.term)
    if value is None or value <= 0:
        return None
    left = translator.term(addition["left"], scope)
    if left.type != integer:
        return None
    try:
        kind, lower, upper = _comparison(translator, premises[0].type)
    except TranslationError:
        return None
    if kind != "le" or lower != zero or upper != left.term:
        return None
    target = w.app(
        require(translator, "Int.lt"), zero,
        w.app(require(translator, "Int.add"), left.term, right.term),
    )
    if claim != target:
        return None
    name = _ensure_positive_addend(translator, value)
    body = w.app(w.global_(name), left.term, premises[0].term)
    return Proof(body, claim, level)


def _linear_positive_contradiction(translator, premises, scope):
    """Refute ``0 = x + k`` from ``0 <= x`` for a positive ground literal ``k``."""
    if len(premises) != 2:
        return None
    integer, _ = translator.sort("int", scope)
    zero = translator.term({"tag": "int", "value": "0"}, scope).term
    order = equality = None
    for premise in premises:
        try:
            kind, lower, upper = _comparison(translator, premise.type)
        except TranslationError:
            if equality is not None:
                return None
            equality = premise
            continue
        if order is not None:
            return None
        order = (kind, lower, upper, premise)
    if order is None or equality is None:
        return None
    kind, lower, upper, order_proof = order
    if kind != "le" or lower != zero:
        return None
    try:
        left, right = translator._eq_parts(equality)
    except TranslationError:
        return None
    if left.type != integer or right != zero:
        return None
    head, arguments = _spine(left.term)
    if head != w.global_("Int.add") or len(arguments) != 2:
        return None
    value = _wire_integer(arguments[1])
    if value is None or value <= 0 or upper != arguments[0]:
        return None
    name = _ensure_positive_addend(translator, value)
    positive = w.app(w.global_(name), arguments[0], order_proof.term)
    predicate = w.app(require(translator, "Int.lt"), w.lift(zero), w.var(0))
    transported = translator.logic.transport(
        integer, 0, left.term, zero, equality.term, predicate, positive, 0,
    )
    false = translator.logic.false()
    body = w.app(require(translator, "lt_irrefl"), zero, transported)
    return Proof(body, false, 0)


def _linear_equality(translator, goal, scope, proof, sign):
    left, right = translator._eq_parts(proof)
    integer, _ = translator.sort("int", scope)
    if left.type != integer:
        raise TranslationError("linear equality requires integer operands")
    le = require(translator, "Int.le")
    claim, level = translator.formula(goal, scope)
    normalized = _normalize_linear_constants(goal, claim)
    _, (a, b) = _spine(normalized)
    same, other = (a, b) if sign == 1 else (b, a)
    varying = _linear_shift_context(same, other, left.term, right)
    if varying is None:
        return _linear_equality_slack(translator, proof, left, right, sign, normalized, claim)
    reflexive = w.app(require(translator, "le_refl"), same)
    anchor = w.lift(same)
    predicate = w.app(le, anchor, varying) if sign == 1 else w.app(le, varying, anchor)
    body = translator.logic.transport(integer, 0, left.term, right, proof.term, predicate,
                                      reflexive, level)
    return Proof(body, claim, level)


def _linear_shift_context(left, right, source, replacement):
    if left == source and right == replacement:
        return w.var(0)
    operator, left_args = _spine(left)
    other_operator, right_args = _spine(right)
    if operator != other_operator or len(left_args) != 2 or len(right_args) != 2:
        return None
    a, b = left_args
    x, y = right_args
    if b == y and operator in (w.global_("Int.add"), w.global_("Int.sub")):
        varying = _linear_shift_context(a, x, source, replacement)
        return None if varying is None else w.app(operator, varying, w.lift(b))
    if a == x and operator == w.global_("Int.add"):
        varying = _linear_shift_context(b, y, source, replacement)
        return None if varying is None else w.app(operator, w.lift(a), varying)
    return None


def _wire_integer(term):
    head, args = _spine(term)
    sign = head.get("id")
    if sign not in {"Int.nonneg", "Int.negSucc"} or len(args) != 1:
        return None
    head, args = _spine(args[0])
    if head == w.global_("Magnitude.zero"):
        magnitude = 0
    elif head == w.global_("Magnitude.positive") and len(args) == 1:
        digits = []
        term = args[0]
        head, args = _spine(term)
        while head == w.global_("Positive.more") and len(args) == 2:
            digit = args[0].get("id", "").removeprefix("Digit.")
            if len(digit) != 1 or digit not in "01234567":
                return None
            digits.append(int(digit))
            head, args = _spine(args[1])
        digit = head.get("id", "").removeprefix("Positive.last")
        if args or len(digit) != 1 or digit not in "1234567":
            return None
        magnitude = int(digit)
        for digit in reversed(digits):
            magnitude = magnitude * 8 + digit
    else:
        return None
    return magnitude if sign == "Int.nonneg" else -magnitude - 1


def _literal_order_proof(translator, left, right, strict):
    a, b = _wire_integer(left), _wire_integer(right)
    if a is None or b is None or not (a < b or (not strict and a == b)):
        return None
    domain = "Int.lt" if strict else "Int.le"
    if translator.declarations[domain]["kind"] == "definition":
        return require(translator, "Order.tt")
    if a == b:
        return w.app(require(translator, "Int.le.refl"), left)
    if b == a + 1:
        step = w.app(require(translator, "Int.lt.next"), left)
        return step if strict else w.app(require(translator, "Int.le.strict"), left, right, step)
    return None


def _linear_equality_slack(translator, proof, left, right, sign, normalized, claim):
    _, (goal_left, goal_right) = _spine(normalized)
    a, b = (left.term, right) if sign == 1 else (right, left.term)
    if goal_left == a:
        start, stop, fixed, varying_left = b, a, goal_right, True
    elif goal_right == b:
        start, stop, fixed, varying_left = a, b, goal_left, False
    else:
        raise TranslationError("linear equality operands do not match the ordered conclusion")
    le = w.global_("Int.le")
    bounds = (start, fixed) if varying_left else (fixed, start)
    base = _literal_order_proof(translator, *bounds, False)
    if base is None:
        raise TranslationError("linear equality operands do not match the ordered conclusion")
    evidence = proof.term
    if start != left.term:
        value = TypedTerm(w.var(0), w.lift(left.type), 0)
        reverse = translator._equality(value, w.lift(left.term))
        evidence = translator.logic.transport(left.type, 0, left.term, right, evidence,
                                              reverse, translator._refl(left), 0)
    predicate = w.app(le, w.var(0), w.lift(fixed)) if varying_left else w.app(le, w.lift(fixed), w.var(0))
    body = translator.logic.transport(left.type, 0, start, stop, evidence, predicate, base, 0)
    return Proof(body, claim, 0)


def _affine_constant(node):
    tag = node["tag"]
    if tag == "int":
        return _decimal(node["value"])
    if tag == "neg":
        value = _affine_constant(node["operand"])
        return None if value is None else -value
    if tag not in {"add", "sub", "mul"}:
        return None
    left, right = node["left"], node["right"]
    if tag == "mul" and left["tag"] != "int" and right["tag"] != "int":
        return None
    a, b = _affine_constant(left), _affine_constant(right)
    if a is None or b is None:
        return None
    value = a + b if tag == "add" else a - b if tag == "sub" else a * b
    return value if value.bit_length() <= 65_536 else None


def _normalize_linear_constants(goal, claim):
    from .arithmetic import _int_literal

    head, arguments = _spine(claim)
    normalized = []
    for node, original in zip((goal["left"], goal["right"]), arguments, strict=True):
        value = _affine_constant(node)
        normalized.append(original if value is None else _int_literal(value))
    return w.app(head, *normalized)


def _ground_order(translator, goal, scope):
    tag = goal["tag"]
    if tag not in {"le", "lt"}:
        raise TranslationError("no checked native linear combination without premises")
    left, right = goal["left"], goal["right"]
    claim, level = translator.formula(goal, scope)
    if tag == "le" and left == right:
        value = translator.term(left, scope).term
        return Proof(w.app(require(translator, "le_refl"), value), claim, level)
    a, b = _affine_constant(left), _affine_constant(right)
    if a is None or b is None:
        raise TranslationError("no checked native linear combination without premises")
    if not (a < b or (tag == "le" and a == b)):
        raise TranslationError("linear literal comparison is false")
    normalized = _normalize_linear_constants(goal, claim)
    term = _literal_order_proof(translator, *_spine(normalized)[1], tag == "lt")
    if term is None:
        raise TranslationError("no checked native linear combination without premises")
    return Proof(term, claim, level)


def _comparison(translator, term):
    head, endpoints = _spine(translator._unfold_function_type(term))
    if head not in (w.global_("Int.le"), w.global_("Int.lt")) or len(endpoints) != 2:
        raise TranslationError("linear order chains require integer order premises")
    return head["id"].split(".")[1], *endpoints


def _order_contradiction(translator, premises, scope):
    comparisons = [_comparison(translator, premise.type) for premise in premises]
    if not any(kind == "lt" for kind, *_ in comparisons):
        raise TranslationError("linear contradiction requires a strict premise")
    false = translator.logic.false()
    if len(premises) == 2:
        strict, other = sorted(zip(comparisons, premises), key=lambda item: item[0][0] != "lt")
        (_, left, right), lt_proof = strict
        (kind, lower, upper), le_proof = other
        zero = translator.term({"tag": "int", "value": "0"}, scope).term
        if kind == "le" and upper == left and lower == right == zero:
            bridge = require(translator, "zero_le_not_lt")
            return Proof(w.app(bridge, left, le_proof.term, lt_proof.term), false, 0)
    _, start, _ = comparisons[0]
    claim = w.app(require(translator, "Int.lt"), start, start)
    cycle = _order_chain(translator, premises, claim, 0)
    irreflexive = require(translator, "lt_irrefl")
    return Proof(w.app(irreflexive, start, cycle.term), false, 0)


def _order_chain(translator, premises, claim, level):
    relationship, start, end = _comparison(translator, claim)
    remaining = [(_comparison(translator, premise.type), premise.term) for premise in premises]
    route = []
    current = start
    while remaining:
        candidates = [i for i, (comparison_, _) in enumerate(remaining) if comparison_[1] == current]
        if len(candidates) != 1:
            raise TranslationError("linear witnesses do not form a single order chain")
        (kind, _, current), proof = remaining.pop(candidates[0])
        route.append((kind, current, proof))
    if current != end:
        raise TranslationError("linear order chain does not reach the conclusion")
    kind, middle, result = route[0]
    for next_kind, right, proof in route[1:]:
        law = f"{kind}_trans" if kind == next_kind else f"{kind}_{next_kind}_trans"
        result = w.app(require(translator, law), start, middle, right, result, proof)
        kind = "lt" if "lt" in (kind, next_kind) else "le"
        middle = right
    if kind != relationship:
        if relationship == "lt":
            raise TranslationError("linear order chain has no strict premise")
        result = w.app(require(translator, "lt_to_le"), start, end, result)
    return Proof(result, claim, level)


def _linear_step(translator, goal, scope, binder, premise, lemma, *arguments):
    proof = translator.proof({"tag": "hyp_ref", "binder": binder}, scope)
    expected, _ = translator.formula(premise, scope)
    if proof.type != expected:
        raise TranslationError("no checked native linear combination for the referenced premise")
    claim, level = translator.formula(goal, scope)
    values = [translator.term(arg, scope).term for arg in arguments]
    return Proof(w.app(require(translator, lemma), *values, proof.term), claim, level)


def _legacy_translator(*, term_handlers=None, proof_handlers=None, bundle_handlers=None,
                       math_registry=_registry, abstract_globals=("Int.lt",),
                       recursor_handler=_bind_program_recursor, **options):
    """Build a translator with the checked arithmetic and sequence handlers."""
    translator = LegacyTranslator(
        sort_handlers={"int": _sort, "seq": _sort, "pair": _pair_sort},
        term_handlers={"int": _literal, "value": _value, "app": _call, "pow": _power,
                       **dict.fromkeys(_OPERATIONS, _operation), **(term_handlers or {})},
        proof_handlers={"core_law": _law, "induction": _signed_induction, "linear": _linear,
                        "least": least_handler,
                        "recursor_base": _recursor_equation, "recursor_step": _recursor_equation,
                        **(proof_handlers or {})},
        bundle_handlers={"functions": _bind_functions, **(bundle_handlers or {})},
        abstract_globals=abstract_globals,
        legacy_recursor_opacity=recursor_handler is _bind_program_recursor,
        **options,
    )
    translator.math_registry = math_registry
    translator.required_math_names = set()
    translator.recursor_handler = recursor_handler
    return translator
