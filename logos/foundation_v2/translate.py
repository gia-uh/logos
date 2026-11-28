"""Elaborate legacy syntax into explicit terms for the native v2 checker."""
from __future__ import annotations

from dataclasses import dataclass, replace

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


def _spine(term):
    arguments = []
    while term["tag"] == "app":
        arguments.append(term["argument"])
        term = term["function"]
    return term, tuple(reversed(arguments))


def _family(term, name, arity):
    head, arguments = _spine(term)
    if (head["tag"] != "global" or not head["id"].startswith(f"logic.{name}.")
            or len(arguments) != arity):
        raise TranslationError(f"expected {name} evidence")
    return head, arguments


def _proposition(term, level):
    return TypedTerm(term, w.universe(level), level + 1)


class LegacyTranslator:
    """Single-artifact elaborator with explicit domain handler maps."""

    def __init__(self, *, sort_handlers=None, term_handlers=None, proof_handlers=None):
        self.sort_handlers = dict(sort_handlers or {})
        self.term_handlers = dict(term_handlers or {})
        self.proof_handlers = dict(proof_handlers or {})
        self.declarations = {}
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
            return self.sort_handlers[sort](self, sort, scope)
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

    def _eq_parts(self, proof):
        family, (domain, left, right) = _family(proof.type, "Eq", 3)
        level = int(family["id"].rsplit(".", 1)[-1])
        return TypedTerm(left, domain, level), right

    @staticmethod
    def _constant_motive(type_, scrutinee):
        return w.lam(scrutinee, w.lift(type_))
