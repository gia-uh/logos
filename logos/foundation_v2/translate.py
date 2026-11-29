"""Elaborate legacy syntax into explicit terms for the native v2 checker."""
from __future__ import annotations

from dataclasses import dataclass, replace
import re

from . import wire as w
from .logic import Logic


class TranslationError(ValueError):
    """An input cannot be elaborated under the registered handlers."""


@dataclass(frozen=True)
class TypedTerm:
    """A term, its inferred type, and the universe of that type."""

    term: w.Term
    type: w.Term
    level: int


@dataclass(frozen=True)
class Proof:
    """Evidence, its proposition, and the universe of that proposition."""

    term: w.Term
    type: w.Term
    level: int


@dataclass(frozen=True)
class Scope:
    """Logical and wire scopes. Proof binders do not occupy legacy indices."""

    depth: int = 0
    symbols: tuple = ()
    bound: tuple = ()
    hypotheses: tuple = ()
    block: tuple | None = None

    def value(self, type_, level, *, symbol=None):
        entry = (self.depth, type_, level)
        if symbol is None:
            return replace(self, depth=self.depth + 1, bound=(*self.bound, entry))
        return replace(self, depth=self.depth + 1,
                       symbols=(*self.symbols, (symbol, entry)))

    def assume(self, name, type_, level):
        if not isinstance(name, str) or not name:
            raise TranslationError("empty or invalid hypothesis binder")
        return replace(self, depth=self.depth + 1,
                       hypotheses=(*self.hypotheses, (name, (self.depth, type_, level))))

    def reference(self, entry):
        depth, type_, level = entry
        distance = self.depth - depth
        return TypedTerm(w.var(distance - 1), w.lift(type_, distance), level)


def _find(entries, key):
    for name, entry in reversed(entries):
        if name == key:
            return entry
    raise TranslationError(f"out-of-scope reference {key!r}")


def _index(entries, index):
    if type(index) is not int or not 0 <= index < len(entries):
        raise TranslationError(f"out-of-scope index {index!r}")
    return index


def _decimal(raw):
    if len(raw) > 20_000:
        raise TranslationError("integer literal exceeds resource limit")
    if not re.fullmatch(r"-?[0-9]+", raw):
        raise TranslationError("invalid signed decimal integer literal")
    digits = raw.removeprefix("-")
    result = 0
    for offset in range(0, len(digits), 500):
        chunk = digits[offset:offset + 500]
        result = result * 10**len(chunk) + int(chunk)
    return -result if raw.startswith("-") else result


def _spine(term):
    arguments = []
    while term["tag"] == "app":
        arguments.append(term["argument"])
        term = term["function"]
    return term, tuple(reversed(arguments))


# Below this many declarations every archived artifact fits the frozen
# checker's work budget in elaboration order, so their bytes stay unchanged.
_PACKAGING_MIN_DECLARATIONS = 40


def _beta_apply(body, arguments):
    result = body
    for argument in arguments:
        if result["tag"] != "lambda":
            break
        result = w.instantiate(result["body"], argument)
    return result


def _inline_application(term, name, body):
    """Substitute ``name`` applied to arguments with its body, beta reduced."""
    count = 0

    def visit(node):
        nonlocal count
        if node["tag"] == "app":
            head, arguments = _spine(node)
            if head["tag"] == "global" and head["id"] == name:
                count += 1
                return _beta_apply(body, arguments)
            return {**node,
                    "function": visit(node["function"]),
                    "argument": visit(node["argument"])}
        if node["tag"] in ("lambda", "pi"):
            return {**node, "domain": visit(node["domain"]), "body": visit(node["body"])}
        return node

    return visit(term), count


def _topological(order, dependencies, keys):
    emitted = []
    emitted_set = set()

    def visit(key):
        if key in emitted_set or key not in keys:
            return
        for dependency in sorted(dependencies[key] & keys, key=order.index):
            visit(dependency)
        emitted_set.add(key)
        emitted.append(key)

    for key in order:
        visit(key)
    return emitted


def _globals(value):
    names = set()

    def visit(node):
        if isinstance(node, dict):
            if node.get("tag") == "global":
                names.add(node["id"])
            else:
                for child in node.values():
                    visit(child)
        elif isinstance(node, (tuple, list)):
            for child in node:
                visit(child)

    visit(value)
    return names


def _abstract(term, names, depth=0):
    match term["tag"]:
        case "global" if term["id"] in names:
            return w.var(depth + len(names) - names.index(term["id"]) - 1)
        case "pi" | "lambda":
            return {**term, "domain": _abstract(term["domain"], names, depth),
                    "body": _abstract(term["body"], names, depth + 1)}
        case "app":
            return w.app(_abstract(term["function"], names, depth),
                         _abstract(term["argument"], names, depth))
        case _:
            return term


def _family(term, name, arity):
    head, arguments = _spine(term)
    if (head["tag"] != "global" or not head["id"].startswith(f"logic.{name}.")
            or len(arguments) != arity):
        raise TranslationError(f"expected {name} evidence")
    return head, arguments


def _proposition(term, level):
    return TypedTerm(term, w.universe(level), level + 1)


def _canonical_implication_alias(declaration):
    """Whether a declaration is the exact transparent alias ``A -> B``.

    The name prefix alone says nothing about the body: a legacy bundle can
    declare any global starting with ``logic.Implies.``.  Only the generated
    definition with the canonical type and body may be unfolded.
    """
    identifier = declaration.get("id", "")
    parts = identifier.split(".")
    if (declaration.get("kind") != "definition" or len(parts) != 4
            or parts[:2] != ["logic", "Implies"]):
        return False
    try:
        domain_level, body_level = int(parts[2]), int(parts[3])
    except ValueError:
        return False
    if domain_level < 0 or body_level < 0:
        return False
    type_ = w.pi(
        w.universe(domain_level),
        w.pi(w.universe(body_level), w.universe(max(domain_level, body_level))),
    )
    body = w.lam(
        w.universe(domain_level),
        w.lam(w.universe(body_level), w.pi(w.var(1), w.var(1))),
    )
    return declaration.get("type") == type_ and declaration.get("body") == body


def _implication_aliases(declarations):
    return frozenset(
        identifier for identifier, declaration in declarations.items()
        if _canonical_implication_alias(declaration)
    )


def _unfold_implication_alias(term, aliases):
    """Replace canonical ``logic.Implies`` applications by the Pi they abbreviate.

    Reuse compares a legacy target against a provider theorem syntactically. The
    v1 implication rule records ``logic.Implies`` while arithmetic providers
    state the same function type directly; unfolding the alias lets an identical
    provider be reused.  Only the canonical generated definitions in ``aliases``
    are unfolded, never a global that merely shares the name prefix.
    """
    if isinstance(term, dict):
        if term.get("tag") == "app":
            function = term["function"]
            if (function.get("tag") == "app"
                    and function.get("function", {}).get("tag") == "global"
                    and function["function"].get("id") in aliases):
                return {
                    "tag": "pi",
                    "domain": _unfold_implication_alias(function["argument"], aliases),
                    "body": w.lift(
                        _unfold_implication_alias(term["argument"], aliases), 1,
                    ),
                }
            return {
                "tag": "app",
                "function": _unfold_implication_alias(function, aliases),
                "argument": _unfold_implication_alias(term["argument"], aliases),
            }
        if term.get("tag") in {"pi", "lambda"}:
            return {
                "tag": term["tag"],
                "domain": _unfold_implication_alias(term["domain"], aliases),
                "body": _unfold_implication_alias(term["body"], aliases),
            }
        return term
    if isinstance(term, list):
        return [_unfold_implication_alias(item, aliases) for item in term]
    return term


class LegacyTranslator:
    """Single-artifact elaborator with explicit domain handler maps."""

    def __init__(self, *, sort_handlers=None, term_handlers=None, proof_handlers=None,
                 pre_handlers=None, bundle_handlers=None, term_schema=None,
                 proof_schema=None, abstract_globals=(), legacy_recursor_opacity=False):
        self.sort_handlers = dict(sort_handlers or {})
        self.term_handlers = dict(term_handlers or {})
        self.proof_handlers = dict(proof_handlers or {})
        self.pre_handlers = dict(pre_handlers or {})
        self.term_schema = {**_TERM_FIELDS, **(term_schema or {})}
        self.proof_schema = {**_PROOF_FIELDS, **(proof_schema or {})}
        self.bundle_handlers = dict(bundle_handlers or {})
        self.abstract_globals = frozenset(abstract_globals)
        self.legacy_recursor_opacity = legacy_recursor_opacity
        self.declarations = {}
        self.provider_roots = set()
        self._sort_levels = [(w.universe(0), 1)]
        self.logic = Logic(self.add)

    def add(self, declaration):
        id_ = declaration["id"]
        previous = self.declarations.setdefault(id_, declaration)
        if previous != declaration:
            raise TranslationError(f"conflicting wire declaration {id_!r}")
        return w.global_(id_)

    def sort(self, sort, scope):
        if sort == "prop":
            return w.universe(0), 1
        if sort in self.sort_handlers:
            domain, level = self.sort_handlers[sort](self, sort, scope)
            if (domain, level) not in self._sort_levels:
                self._sort_levels.append((domain, level))
            return domain, level
        raise TranslationError(f"unsupported legacy sort {sort!r}")

    def formula(self, node, scope):
        result = self.term(node, scope)
        if result.type["tag"] != "universe":
            raise TranslationError("expected a proposition")
        return result.term, result.type["level"]

    def term(self, node, scope):
        match node["tag"]:
            case "bound":
                index = _index(scope.bound, node["index"])
                return scope.reference(scope.bound[-1 - index])
            case "symbol":
                return scope.reference(_find(scope.symbols, node["id"]))
            case "false":
                return _proposition(self.logic.false(), 0)
            case "not":
                domain, level = self.formula(node["operand"], scope)
                return _proposition(self._arrow(domain, level), level)
            case "implies":
                left, ll = self.formula(node["left"], scope)
                right, rl = self.formula(node["right"], scope)
                return _proposition(self._arrow(left, ll, right, rl), max(ll, rl))
            case "and" | "or":
                left, ll = self.formula(node["left"], scope)
                right, rl = self.formula(node["right"], scope)
                family = self.logic.pair(ll, rl, sum_=node["tag"] == "or")
                return _proposition(w.app(family, left, right), max(ll, rl))
            case "forall" | "exists":
                domain, dl = self.sort(node["sort"], scope)
                body, bl = self.formula(node["body"], scope.value(domain, dl))
                if node["tag"] == "forall":
                    result = w.pi(domain, body)
                else:
                    result = w.app(self.logic.exists(dl, bl), domain, w.lam(domain, body))
                return _proposition(result, max(dl, bl))
            case "eq":
                left = self.term(node["left"], scope)
                right = self.term(node["right"], scope)
                if left.level != right.level:
                    raise TranslationError("equality operands have different sorts")
                return _proposition(self._equality(left, right.term), left.level)
            case tag if tag in self.term_handlers:
                return self.term_handlers[tag](self, node, scope)
            case tag:
                raise TranslationError(f"unsupported legacy term {tag!r}")

    def _arrow(self, domain, dl, body=None, bl=0):
        # Transparent aliases retain the distinction between the v1 evidence
        # rules for negation, implication, and universal quantification.
        if body is None:
            id_ = f"logic.Not.{dl}"
            arrow = self.add(w.definition(
                id_, w.pi(w.universe(dl), w.universe(dl)),
                w.lam(w.universe(dl), w.pi(w.var(0), self.logic.false())),
            ))
            return w.app(arrow, domain)
        id_ = f"logic.Implies.{dl}.{bl}"
        arrow = self.add(w.definition(
            id_, w.pi(w.universe(dl), w.pi(w.universe(bl), w.universe(max(dl, bl)))),
            w.lam(w.universe(dl), w.lam(w.universe(bl), w.pi(w.var(1), w.var(1)))),
        ))
        return w.app(arrow, domain, body)

    def _equality(self, left, right):
        return w.app(self.logic.equality(left.level), left.type, left.term, right)

    def _refl(self, value):
        return w.app(self.logic.constructor(self.logic.equality(value.level), "refl"),
                     value.type, value.term)

    def _unfold_function_type(self, term):
        head, arguments = _spine(term)
        while head["tag"] == "global" and head["id"].startswith("legacy.function."):
            declaration = self.declarations[head["id"]]
            if declaration["kind"] != "definition":
                break
            term = declaration["body"]
            for argument in arguments:
                term = w.instantiate(term["body"], argument) if term["tag"] == "lambda" else w.app(term, argument)
            head, arguments = _spine(term)
        return term

    def _family(self, type_, name, arity):
        return _family(self._unfold_function_type(type_), name, arity)

    def _eq_parts(self, proof):
        family, (domain, left, right) = self._family(proof.type, "Eq", 3)
        level = int(family["id"].rsplit(".", 1)[-1])
        return TypedTerm(left, domain, level), right

    @staticmethod
    def _constant_motive(type_, scrutinee):
        return w.lam(scrutinee, w.lift(type_))

    def _hypothesis(self, node, name, premise, level, scope):
        body = self.proof(node, scope.assume(name, premise, level))
        return Proof(w.lam(premise, body.term), w.lift(body.type, -1), body.level)

    def proof(self, node, scope):
        tag = node["tag"]
        if tag in self.pre_handlers:
            handled = self.pre_handlers[tag](self, node, scope)
            if handled is not None:
                return handled

        def child(key):
            return self.proof(node[key], scope)

        def formula(key):
            return self.formula(node[key], scope)

        match tag:
            case "hyp_ref":
                binding = scope.reference(_find(scope.hypotheses, node["binder"]))
                return Proof(binding.term, binding.type, binding.level)
            case "implies_intro":
                premise, level = formula("premise")
                body = self._hypothesis(node["body"], node["binder"], premise, level, scope)
                return Proof(body.term, self._arrow(premise, level, body.type, body.level),
                             max(level, body.level))
            case "implies_elim":
                implication, premise = child("implication"), child("premise")
                head, (domain, conclusion) = self._family(implication.type, "Implies", 2)
                self._same(domain, premise.type)
                output = int(head["id"].rsplit(".", 1)[-1])
                return Proof(w.app(implication.term, premise.term), conclusion, output)
            case "not_intro":
                implication = child("proof")
                head, (premise, conclusion) = self._family(implication.type, "Implies", 2)
                self._same(conclusion, self.logic.false())
                input_level = int(head["id"].split(".")[-2])
                return Proof(implication.term, self._arrow(premise, input_level), input_level)
            case "not_elim":
                negation, premise = child("negation"), child("premise")
                _, (domain,) = self._family(negation.type, "Not", 1)
                self._same(domain, premise.type)
                return Proof(w.app(negation.term, premise.term), self.logic.false(), 0)
            case "ex_falso":
                absurdity = child("proof")
                conclusion, level = formula("conclusion")
                family = self.logic.false()
                self._same(family, absurdity.type)
                motive = self._constant_motive(conclusion, family)
                return Proof(self.logic.eliminate(family, level, motive, absurdity.term),
                             conclusion, level)
            case "forall_intro":
                domain, dl = self.sort(node["sort"], scope)
                body = self.proof(node["body"], scope.value(domain, dl))
                return Proof(w.lam(domain, body.term), w.pi(domain, body.type),
                             max(dl, body.level))
            case "forall_elim":
                proof = child("proof")
                type_ = self._unfold_function_type(proof.type)
                if type_["tag"] != "pi":
                    raise TranslationError("expected universal evidence")
                value = self.term(node["term"], scope)
                result = w.instantiate(type_["body"], value.term)
                return Proof(w.app(proof.term, value.term), result,
                             self._level(result, scope, proof.level))
            case "exists_intro":
                goal, level = formula("goal")
                family, (domain, predicate) = self._family(goal, "Exists", 2)
                witness = self.term(node["witness"], scope)
                body = child("proof")
                self._same(w.instantiate(predicate["body"], witness.term), body.type)
                intro = self.logic.constructor(family, "intro")
                return Proof(w.app(intro, domain, predicate, witness.term, body.term), goal, level)
            case "exists_elim":
                proof = child("proof")
                family, (domain, predicate) = self._family(proof.type, "Exists", 2)
                dl, pl = map(int, family["id"].split(".")[-2:])
                if domain == w.universe(0):
                    raise TranslationError("v1 existential elimination excludes proposition binders")
                inner = scope.value(domain, dl)
                premise = predicate["body"]
                body = self._hypothesis(node["body"], node["binder"], premise, pl, inner)
                conclusion = w.lift(body.type, -1)
                motive = self._constant_motive(conclusion, proof.type)
                method = w.lam(domain, body.term)
                result = self.logic.eliminate(family, body.level, domain, predicate,
                                              motive, method, proof.term)
                return Proof(result, conclusion, body.level)
            case "and_intro" | "or_intro_l" | "or_intro_r":
                if tag == "and_intro":
                    left, right = child("left"), child("right")
                    a, al, b, bl = left.type, left.level, right.type, right.level
                    suffix, values = "intro", (left.term, right.term)
                else:
                    selected = child("proof")
                    other, level = formula("other")
                    if tag == "or_intro_l":
                        a, al, b, bl = selected.type, selected.level, other, level
                        suffix = "left"
                    else:
                        a, al, b, bl = other, level, selected.type, selected.level
                        suffix = "right"
                    values = (selected.term,)
                family = self.logic.pair(al, bl, sum_=tag != "and_intro")
                return Proof(w.app(self.logic.constructor(family, suffix), a, b, *values),
                             w.app(family, a, b), max(al, bl))
            case "and_elim_l" | "and_elim_r":
                proof = child("proof")
                family, (a, b) = self._family(proof.type, "And", 2)
                levels = tuple(map(int, family["id"].split(".")[-2:]))
                index = int(tag == "and_elim_r")
                conclusion, level = (a, b)[index], levels[index]
                motive = self._constant_motive(conclusion, proof.type)
                method = w.lam(a, w.lam(w.lift(b), w.var(1 - index)))
                result = self.logic.eliminate(family, level, a, b, motive, method, proof.term)
                return Proof(result, conclusion, level)
            case "or_elim":
                proof = child("proof")
                family, (a, b) = self._family(proof.type, "Or", 2)
                al, bl = map(int, family["id"].split(".")[-2:])
                left = self._hypothesis(node["left"], node["binder"], a, al, scope)
                right = self._hypothesis(node["right"], node["binder"], b, bl, scope)
                self._same(left.type, right.type)
                result = self.logic.cases(a, b, left.type, left.term, right.term,
                                          proof.term, al, bl, left.level)
                return Proof(result, left.type, left.level)
            case "refl":
                value = self.term(node["term"], scope)
                return Proof(self._refl(value), self._equality(value, value.term), value.level)
            case "symm" | "trans" | "congr" | "eq_subst":
                return self._derive_equality(node, scope)
            case "have":
                fact = child("proof")
                statement, level = formula("statement")
                self._same(statement, fact.type)
                body = self._hypothesis(node["body"], node["binder"], statement, level, scope)
                return replace(body, term=w.app(body.term, fact.term))
            case "note":
                if not isinstance(node["text"], str) or not node["text"].strip():
                    raise TranslationError("empty proof note")
                return child("body")
            case "block":
                return self._block(node, scope)
            case "step_ref":
                if scope.block is None:
                    raise TranslationError("out-of-scope block reference")
                entry = scope.reference(_find(scope.block, node["index"]))
                return Proof(entry.term, entry.type, entry.level)
            case "theorem_ref" | "axiom_ref":
                return self._reference(tag, node["id"], scope)
            case _ if tag in self.proof_handlers:
                return self.proof_handlers[tag](self, node, scope)
            case _:
                raise TranslationError(f"unsupported legacy evidence {tag!r}")

    def _same(self, left, right):
        # Keep the source logical constructors distinct even where the
        # foundation gives them definitionally equal representations.
        left = self._unfold_function_type(left)
        right = self._unfold_function_type(right)
        if left == right:
            return
        lh, la = _spine(left)
        rh, ra = _spine(right)
        def logical_head(head):
            return head["tag"] == "pi" or (
                head["tag"] == "global" and head["id"].startswith("logic.")
            )
        if logical_head(lh) and logical_head(rh):
            if lh["tag"] == rh["tag"] == "pi":
                self._same(lh["domain"], rh["domain"])
                self._same(lh["body"], rh["body"])
            elif lh != rh or len(la) != len(ra):
                raise TranslationError("different logical constructors in legacy judgment")
            else:
                for a, b in zip(la, ra, strict=True):
                    self._same(a, b)
        elif (self.legacy_recursor_opacity
              and any(name.startswith("program.recursor.") for name in _globals(left) | _globals(right))):
            raise TranslationError("legacy recursor equality requires explicit base or step evidence")

    def _level(self, proposition, scope, upper):
        head, arguments = _spine(proposition)
        if head["tag"] == "var" and not arguments:
            entries = [entry for _, entry in (*scope.symbols, *scope.hypotheses)]
            for entry in (*entries, *scope.bound):
                reference = scope.reference(entry)
                if reference.term == head and reference.type["tag"] == "universe":
                    return reference.type["level"]
        if head["tag"] == "global" and head["id"].startswith("logic."):
            parts = head["id"].split(".")
            if parts[1] in {"True", "False"}:
                return 0
            return max(map(int, parts[2:]))
        if head["tag"] == "pi":
            domain = head["domain"]
            for type_, level in self._sort_levels:
                if domain == type_:
                    return max(level, self._level(head["body"], scope.value(domain, level), upper))
        # A domain-defined predicate can be opaque to the logical elaborator.
        # The native checker validates any universe annotation that uses it.
        return upper

    def _derive_equality(self, node, scope):
        tag = node["tag"]
        equality = self.proof(node["equality" if tag == "eq_subst"
                                    else "left" if tag == "trans" else "proof"], scope)
        left, right = self._eq_parts(equality)
        inner = scope.value(left.type, left.level)
        if tag == "eq_subst":
            predicate, level = self.formula(node["context"], inner)
            premise = self.proof(node["proof"], scope)
            self._same(w.instantiate(predicate, left.term), premise.type)
            head, arguments = _spine(predicate)
            if head == w.global_(f"logic.Eq.{level}") and len(arguments) == 3:
                range_, fixed, varying = arguments
                if fixed == w.lift(w.instantiate(varying, left.term)):
                    value = TypedTerm(w.instantiate(varying, left.term), w.lift(range_, -1), level)
                    if premise.term == self._refl(value):
                        function = w.lam(left.type, varying)
                        result = self.logic._congruence(left.type, left.level, value.type, level,
                                                       function, left.term, right, equality.term)
                        return Proof(result, w.instantiate(predicate, right), level)
            base = premise.term
        elif tag == "symm":
            value = TypedTerm(w.var(0), w.lift(left.type), left.level)
            predicate = self._equality(value, w.lift(left.term))
            base, level = self._refl(left), left.level
        elif tag == "trans":
            other = self.proof(node["right"], scope)
            _, end = self._eq_parts(other)
            lifted = TypedTerm(w.lift(left.term), w.lift(left.type), left.level)
            predicate = self._equality(lifted, w.var(0))
            expected = self._equality(replace(left, term=right), end)
            self._same(expected, other.type)
            # The annotated application makes the kernel check the common
            # middle term even when the second equality is definitionally equal.
            result = self.logic.transport(
                w.lift(left.type), left.level, w.lift(right), w.lift(end), w.var(0),
                w.lift(predicate, cutoff=1), w.lift(equality.term), left.level,
            )
            term = w.app(w.lam(expected, result), other.term)
            return Proof(term, self._equality(left, end), left.level)
        else:
            value = self.term(node["context"], inner)
            lhs = replace(value, term=w.instantiate(value.term, left.term),
                          type=w.instantiate(value.type, left.term))
            predicate = self._equality(
                replace(lhs, term=w.lift(lhs.term), type=w.lift(lhs.type)), value.term,
            )
            base, level = self._refl(lhs), lhs.level
        result = self.logic.transport(left.type, left.level, left.term, right,
                                      equality.term, predicate, base, level)
        return Proof(result, w.instantiate(predicate, right), level)

    @staticmethod
    def _close(term, domains, binder):
        for domain in reversed(domains):
            term = binder(domain, term)
        return term

    def _reference(self, tag, id_, scope):
        records = self._axioms if tag == "axiom_ref" else self._lemmas
        if id_ not in records:
            raise TranslationError(f"unknown {tag} {id_!r}")
        if tag == "theorem_ref" and id_ not in self._checked_lemmas:
            if id_ in self._active_lemmas:
                raise TranslationError(f"cyclic theorem reference {id_!r}")
            self._active_lemmas.add(id_)
            record = records[id_]
            if id_ not in self._statements:
                self._statements[id_] = self.formula(record["statement"], self._scope)
            self._checked_theorem(id_, record["proof"], self._statements[id_])
            self._active_lemmas.remove(id_)
            self._checked_lemmas.add(id_)
        proposition, level = self._statements[id_]
        symbols = dict(scope.symbols)
        arguments = [scope.reference(symbols[name]).term for name, _ in self._scope.symbols]
        return Proof(w.app(w.global_(id_), *arguments),
                     w.lift(proposition, scope.depth - self._scope.depth), level)

    def _constructor_families(self):
        families = {}
        for declaration in self.declarations.values():
            if declaration.get("kind") != "inductive":
                continue
            for constructor in declaration.get("constructors", ()):
                families[constructor["id"]] = declaration["id"]
        return families

    def _abstract_proof(self, type_, body):
        # A theorem checked with neutral parameters avoids repeatedly unfolding
        # the same arithmetic operations while checking its logical proof.
        body_globals = _globals(body)
        selected = self.abstract_globals & body_globals
        if not selected:
            return body
        # A definition is neutral only when no proof term inhabits its
        # unfolding.  A constructor keeps its inductive type (Order.tt has
        # type Order.unit while it proves a concrete Int.lt), so replacing
        # the definition with a parameter would leave it ill-typed.
        families = self._constructor_families()
        unfolded = set()
        for name in selected:
            unfolded |= _globals(self.declarations.get(name, {}).get("body"))
        if any(families.get(name) in unfolded for name in body_globals):
            return body
        used = _globals(type_) | body_globals
        parameters = {}
        for id_, declaration in self.declarations.items():
            domain = declaration.get("type")
            if (domain is not None and id_ in used
                    and (id_ in selected or _globals(domain) & parameters.keys())):
                parameters[id_] = domain
        # A concrete declaration whose type spells the unfolding of a selected
        # definition cannot consume a term left neutral at that definition: the
        # checker would have to convert the parameter's type with the unfolded
        # one.  le_lt_trans spells Int.compare and Order.acceptlt directly, so
        # an abstract lt_to_le proof is rejected at the helper.  Keep the direct
        # proof, which is well typed and still closes the same statement.
        if unfolded and any(
                _globals(self.declarations[name].get("type")) & unfolded
                for name in body_globals - parameters.keys()
                if name in self.declarations):
            return body
        if not parameters:
            return body
        names = tuple(parameters)
        helper_type = _abstract(type_, names)
        helper_body = _abstract(body, names)
        for index in range(len(names) - 1, -1, -1):
            domain = _abstract(parameters[names[index]], names[:index])
            helper_type = w.pi(domain, helper_type)
            helper_body = w.lam(domain, helper_body)
        name = f"logic.checked.{len(self.declarations)}"
        helper = self.add(w.theorem(name, helper_type, helper_body))
        return w.app(helper, *(w.global_(id_) for id_ in names))

    def _checked_theorem(self, id_, node, statement):
        proposition, _ = statement
        proof = self.proof(node, self._scope)
        self._same(proposition, proof.type)
        type_ = self._close(proposition, self._domains, w.pi)
        body = self._close(proof.term, self._domains, w.lam)
        self.add(w.theorem(id_, type_, self._abstract_proof(type_, body)))

    def _reuse_direct_theorem(self, target):
        # The caller already elaborated every argument. Reuse only a checked
        # provider theorem of the identical type, preserving named legacy lemmas.
        selected = self.declarations[target]
        type_, body = selected["type"], selected["body"]
        aliases = _implication_aliases(self.declarations)
        normalized = _unfold_implication_alias(type_, aliases)
        remaining = normalized
        binders = 0
        while body["tag"] == "lambda":
            if remaining["tag"] != "pi" or body["domain"] != remaining["domain"]:
                return
            body, remaining = body["body"], remaining["body"]
            binders += 1
        head, arguments = _spine(body)
        if head["tag"] != "global" or arguments != tuple(w.var(i) for i in reversed(range(binders))):
            return
        name = head["id"]
        original = self.declarations.get(name)
        if (name == target or name in self._lemmas or original is None or original["kind"] != "theorem"
                or _unfold_implication_alias(original["type"], aliases) != normalized):
            return
        others = [entry for key, entry in self.declarations.items() if key not in {name, target}]
        if name in _globals(others):
            return
        self.declarations = {
            (target if key == name else key): (
                {**entry, "id": target, "type": type_} if key == name else entry
            )
            for key, entry in self.declarations.items() if key != target
        }

    def _inline_single_use_lemmas(self, target):
        # A composed bundle proves its target by applying one closed derived
        # lemma.  Checking the closed lemma and then applying it costs more
        # than checking the same proof once in the open target context, so
        # substitute a lemma that nothing else references and drop it.
        if len(self.declarations) < _PACKAGING_MIN_DECLARATIONS:
            return
        selected = self.declarations[target]
        body = selected["body"]
        for name in list(self.declarations):
            if name == target or name not in self._lemmas:
                continue
            candidate = self.declarations[name]
            if candidate.get("kind") != "theorem":
                continue
            if name in _globals(selected["type"]):
                continue
            others = [entry for key, entry in self.declarations.items()
                      if key not in {name, target}]
            if name in _globals(others):
                continue
            inlined, count = _inline_application(body, name, candidate["body"])
            if count != 1:
                continue
            body = inlined
            del self.declarations[name]
        self.declarations[target] = {**selected, "body": body}

    def _package(self, declarations, target):
        # The frozen checker shares one table across the whole artifact.  Large
        # artifacts press its fixed work budget, and the order in which the
        # providers are checked decides whether the heavy comparison chain is
        # still in that table when the target is checked.  Emit the largest
        # proof-referenced provider cone first, in the declaration order the
        # provider was elaborated in, then every remaining declaration in
        # topological order.  Small artifacts keep their elaboration order.
        if len(declarations) < _PACKAGING_MIN_DECLARATIONS:
            return declarations
        pool = {item["id"]: item for item in declarations}
        order = [item["id"] for item in declarations]
        owner = {}
        for item in declarations:
            owner[item["id"]] = item["id"]
            for member in [*item.get("constructors", ()), *item.get("eliminators", ())]:
                owner[member["id"]] = item["id"]
        dependencies = {
            key: {owner[name] for name in _globals(item) if name in owner} - {key}
            for key, item in pool.items()
        }
        roots = [name for name in order
                 if name in self.provider_roots and name != target]
        if not roots:
            return declarations

        def cone(root):
            seen = set()
            pending = [root]
            while pending:
                key = pending.pop()
                if key in seen:
                    continue
                seen.add(key)
                pending.extend(dependencies[key])
            return seen

        root = max(roots, key=lambda name: (len(cone(name)), -order.index(name)))
        block = cone(root)
        prefix = [key for key in order if key in block and key != target]
        rest = _topological(order, dependencies, set(order) - block - {target})
        return [pool[key] for key in (*prefix, *rest, target)]

    def translate(self, bundle, *, program_ref=None):
        """Translate a decoded v1 bundle. The output still needs native replay."""
        _validate_bundle(bundle, self.term_schema, self.proof_schema, self.sort_handlers)
        provider_statements = self._validate_statements(bundle)
        self.bundle = bundle
        self._scope = Scope()
        self._domains = []
        self._active_lemmas = set()
        self._checked_lemmas = set()
        self._axioms = {entry["id"]: entry for entry in bundle["custom_axioms"]}
        self._lemmas = {entry["id"]: entry for entry in bundle["lemmas"]}
        for declaration in bundle["declarations"]:
            domain, level = self.sort(declaration["sort"], self._scope)
            self._domains.append(domain)
            self._scope = self._scope.value(domain, level, symbol=declaration["id"])
        self._bundle_declarations("functions")
        self._statements = {}
        for id_, entry in self._axioms.items():
            proposition, level = self.formula(entry["statement"], self._scope)
            self._statements[id_] = proposition, level
            closed = self._close(proposition, self._domains, w.pi)
            self.add(w.postulate(id_, closed, f"declared v1 custom axiom: {id_}"))
        for index, (id_, entry) in enumerate(self._lemmas.items()):
            if id_ in provider_statements:
                # Domain syntax can need native type checking even when a
                # legacy lemma's proof is unreachable.
                proposition, level = self.formula(entry["statement"], self._scope)
                self._statements[id_] = proposition, level
                sort = self._close(w.universe(level), self._domains, w.pi)
                body = self._close(proposition, self._domains, w.lam)
                name = f"legacy.statement.{index}"
                while name in self._axioms or name in self._lemmas:
                    name += "."
                self.add(w.definition(name, sort, body))
        self._bundle_declarations("programs")
        target = bundle.get("name") or "legacy.target"
        occupied = self.declarations.keys() | self._lemmas.keys()
        if target in occupied or target.startswith("logic.") or len(target.encode()) > 128:
            target = "legacy.target"
            while target in occupied:
                target += "."
        self._checked_theorem(target, bundle["proof"], self.formula(bundle["target"], self._scope))
        self._reuse_direct_theorem(target)
        # Source-bound program evidence keeps its elaboration order: its
        # obligations are replayed against the live source, and their order is
        # fixed by that replay rather than by the chain budget.
        if program_ref is None:
            self._inline_single_use_lemmas(target)
            declarations = self._package(list(self.declarations.values()), target)
        else:
            declarations = list(self.declarations.values())
        referenced = _globals(declarations)
        declarations = [
            {**item, "eliminators": [entry for entry in item["eliminators"]
                                     if entry["id"] in referenced]}
            if item["kind"] == "inductive" else item
            for item in declarations
        ]
        return w.encode(declarations, target, program_ref=program_ref)

    def _validate_statements(self, bundle):
        symbols = {entry["id"]: entry["sort"] for entry in bundle["declarations"]}
        functions = {entry["id"]: entry for entry in bundle.get("functions", [])}

        def infer(node, bound):
            nonlocal needs_provider
            tag = node["tag"]
            def expect(key, sort):
                actual = infer(node[key], bound)
                if actual is not None and sort is not None and actual != sort:
                    raise TranslationError(f"legacy {tag} expects {sort}, got {actual}")

            if tag == "symbol":
                if node["id"] not in symbols:
                    raise TranslationError(f"undeclared legacy symbol {node['id']!r}")
                return symbols[node["id"]]
            if tag == "bound":
                return bound[-1 - _index(bound, node["index"])]
            if tag in {"forall", "exists"}:
                actual = infer(node["body"], (*bound, node["sort"]))
                if actual not in {"prop", None}:
                    raise TranslationError("legacy quantifier body must be a proposition")
                return "prop"
            if tag == "eq":
                expect("right", infer(node["left"], bound))
                return "prop"
            if tag == "app":
                declaration = functions.get(node["id"])
                if declaration is None or len(node["args"]) != len(declaration["params"]):
                    raise TranslationError("unknown legacy function or incorrect argument count")
                for arg, sort in zip(node["args"], declaration["params"], strict=True):
                    if infer(arg, bound) not in {sort, None}:
                        raise TranslationError("legacy function argument sort mismatch")
                return declaration["result"]
            if tag == "int":
                _decimal(node["value"])
            rule = _SORT_RULES.get(tag)
            if rule is None:
                needs_provider = True
                return None
            result, fields = rule
            for key, sort in fields:
                expect(key, sort)
            return result

        provider_statements = set()
        for entry in [{"statement": bundle["target"], "id": None},
                      *bundle["custom_axioms"], *bundle["lemmas"]]:
            needs_provider = False
            if infer(entry["statement"], ()) not in {"prop", None}:
                raise TranslationError("legacy statement must be a proposition")
            if needs_provider:
                provider_statements.add(entry["id"])
        return provider_statements

    def _bundle_declarations(self, key):
        if self.bundle.get(key):
            if key not in self.bundle_handlers:
                raise TranslationError(f"no bundle handler for {key}")
            self.bundle_handlers[key](self, self.bundle[key], self._scope)

    def _block(self, node, scope):
        steps = node["steps"]
        result = _index(steps, node["result"])
        entries = {}
        active = set()
        bindings = []
        current = replace(scope, block=())

        def visit(index):
            nonlocal current
            _index(steps, index)
            if index in entries:
                return
            if index in active:
                raise TranslationError("cyclic proof block")
            active.add(index)
            for dependency in _step_dependencies(steps[index]):
                visit(dependency)
            active.remove(index)
            proof = self.proof(steps[index], current)
            entries[index] = (current.depth, proof.type, proof.level)
            bindings.append(proof)
            current = replace(current, depth=current.depth + 1, block=tuple(entries.items()))

        visit(result)
        selected = current.reference(entries[result])
        term, type_ = selected.term, selected.type
        for binding in reversed(bindings):
            term = w.app(w.lam(binding.type, term), binding.term)
            type_ = w.instantiate(type_, binding.term)
        return Proof(term, type_, selected.level)


def _step_dependencies(node):
    if isinstance(node, list):
        for item in node:
            yield from _step_dependencies(item)
    elif isinstance(node, dict):
        if node.get("tag") == "step_ref":
            yield node["index"]
        elif node.get("tag") != "block":
            for value in node.values():
                yield from _step_dependencies(value)


_TERM_FIELDS = {
    **dict.fromkeys("add sub mul div eq le lt and or implies".split(), "left:T right:T"),
    **dict.fromkeys("neg not".split(), "operand:T"),
    **dict.fromkeys("len sorted".split(), "seq:T"),
    **dict.fromkeys("forall exists".split(), "name:s sort:S body:T"),
    "nth": "seq:T index:T", "pow": "base:T exponent:u", "false": "",
    "bound": "index:n", "symbol": "id:s", "int": "value:s", "app": "id:s args:Ts",
    "value": "op:s args:Ts",
}

_PROOF_FIELDS = {
    **dict.fromkeys("axiom_ref theorem_ref program_ref".split(), "id:s"),
    "recursor_base": "id:s parameters?:Ts",
    **dict.fromkeys("not_intro and_elim_l and_elim_r symm".split(), "proof:P"),
    **dict.fromkeys("and_intro trans".split(), "left:P right:P"),
    **dict.fromkeys("or_intro_l or_intro_r".split(), "proof:P other:T"),
    "implies_intro": "binder:s premise:T body:P", "implies_elim": "implication:P premise:P",
    "or_elim": "proof:P binder:s left:P right:P", "not_elim": "negation:P premise:P",
    "ex_falso": "proof:P conclusion:T", "hyp_ref": "binder:s", "refl": "term:T",
    "congr": "context:T proof:P", "forall_intro": "name:s sort:S body:P",
    "forall_elim": "proof:P term:T", "exists_intro": "goal:T witness:T proof:P",
    "exists_elim": "proof:P name:s binder:s body:P", "eq_subst": "equality:P context:T proof:P",
    "induction": "bound:T name:s predicate:T base:P step:P",
    "least": "bound:T name:s predicate:T nonempty:P", "recursor_step": "id:s argument:T proof:P parameters?:Ts",
    "core_law": "id:s args:Ts", "block": "steps:Ps result:n", "step_ref": "index:n",
    "linear": "conclusion:T terms:Ls", "have": "binder:s statement:T proof:P body:P",
    "note": "text:s body:P",
}


_SORT_RULES = {
    **dict.fromkeys(("add", "sub", "mul", "div"), ("int", (("left", "int"), ("right", "int")))),
    **dict.fromkeys(("le", "lt"), ("prop", (("left", "int"), ("right", "int")))),
    **dict.fromkeys(("and", "or", "implies"), ("prop", (("left", "prop"), ("right", "prop")))),
    "int": ("int", ()), "false": ("prop", ()),
    "not": ("prop", (("operand", "prop"),)), "neg": ("int", (("operand", "int"),)),
    "pow": ("int", (("base", "int"),)), "len": ("int", (("seq", "seq"),)),
    "nth": ("int", (("seq", "seq"), ("index", "int"))), "sorted": ("prop", (("seq", "seq"),)),
}


def _object(value, fields, optional=()):
    if not isinstance(value, dict) or not set(fields) <= value.keys() <= set(fields) | set(optional):
        raise TranslationError(f"invalid legacy object, expected fields {', '.join(fields)}")


def _validate(value, kind, term_schema, proof_schema, sorts):
    if kind in {"Ts", "Ps", "Ls", "Ss"}:
        if not isinstance(value, list):
            raise TranslationError("expected a legacy array")
        for item in value:
            _validate(item, kind[0], term_schema, proof_schema, sorts)
    elif kind in {"T", "P", "L"}:
        if kind == "L":
            _object(value, ("binder", "coefficient"))
            for item in value.values():
                _validate(item, "s", term_schema, proof_schema, sorts)
            return
        schema = term_schema if kind == "T" else proof_schema
        tag = value.get("tag") if isinstance(value, dict) else None
        if not isinstance(tag, str) or tag not in schema:
            raise TranslationError(f"unknown legacy syntax {tag!r}")
        fields = dict(field.split(":") for field in schema[tag].split())
        required = [key for key in fields if not key.endswith("?")]
        optional = [key[:-1] for key in fields if key.endswith("?")]
        _object(value, ("tag", *required), optional)
        for key, field_kind in fields.items():
            key = key.removesuffix("?")
            if key in value:
                _validate(value[key], field_kind, term_schema, proof_schema, sorts)
    elif kind == "s" and not isinstance(value, str):
        raise TranslationError("expected a legacy string")
    elif kind == "S" and (not isinstance(value, str) or value not in sorts):
        raise TranslationError(f"invalid legacy sort {value!r}")
    elif kind in {"n", "u"}:
        limit = 2**32 if kind == "u" else 2**64
        if type(value) is not int or not 0 <= value < limit:
            raise TranslationError("invalid unsigned legacy integer")


def _validate_bundle(bundle, term_schema, proof_schema, sort_handlers):
    from logos.core_laws import LAWS

    sorts = {"int", "prop", "seq", "pair"} | sort_handlers.keys()

    def validate(value, kind):
        _validate(value, kind, term_schema, proof_schema, sorts)

    _object(bundle, ("format", "theory", "declarations", "custom_axioms",
                     "lemmas", "target", "proof"),
            ("name", "functions", "programs", "annotations"))
    if (bundle["format"], bundle["theory"]) != ("logos-proof-v1", "logos-core-v1"):
        raise TranslationError("unsupported legacy proof format or theory")
    if bundle.get("name") is not None:
        validate(bundle["name"], "s")
    ids = set(LAWS)
    for key, fields, optional in (
        ("declarations", {"id": "s", "name": "s", "sort": "S"}, ()),
        ("custom_axioms", {"id": "s", "statement": "T"}, ()),
        ("lemmas", {"id": "s", "statement": "T", "proof": "P"}, ()),
        ("functions", {"id": "s", "name": "s", "params": "Ss", "result": "S"},
         ("body", "recursor")),
        ("programs", {"id": "s"}, None),
    ):
        entries = bundle.get(key, [])
        if not isinstance(entries, list):
            raise TranslationError(f"expected an array for {key}")
        for entry in entries:
            _object(entry, fields, optional if optional is not None else (entry if isinstance(entry, dict) else ()))
            for field, kind in fields.items():
                validate(entry[field], kind)
            id_ = entry["id"]
            if not id_ or id_ in ids:
                raise TranslationError(f"empty, duplicate or reserved legacy ID {id_!r}")
            ids.add(id_)
            if key == "functions":
                if entry.get("body") is not None:
                    validate(entry["body"], "T")
                if entry.get("recursor") is not None:
                    _object(entry["recursor"], ("base", "step"))
                    for term in entry["recursor"].values():
                        validate(term, "T")
                if entry.get("body") is not None and entry.get("recursor") is not None:
                    raise TranslationError("function has both a body and a recursor")
    annotations = bundle.get("annotations", {})
    _object(annotations, (), ("claim", "strategy", "contract"))
    for key in ("claim", "strategy"):
        if annotations.get(key) is not None:
            validate(annotations[key], "s")
    contract = annotations.get("contract", [])
    if not isinstance(contract, list):
        raise TranslationError("expected a legacy contract array")
    for clause in contract:
        _object(clause, ("kind", "name"), ("line",))
        validate(clause["kind"], "s")
        validate(clause["name"], "s")
        if clause.get("line") is not None:
            validate(clause["line"], "n")
    validate(bundle["target"], "T")
    validate(bundle["proof"], "P")
