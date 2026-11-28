"""Elaborate the legacy least-element rule from a checked nonempty witness.

The v1 kernel has a ``least`` evidence rule: from a lower bound and a proof
that the bounded predicate is nonempty it derives the least witness and its
minimality.  The v2 foundation has no such rule.  This adapter supplies the
one case it can justify from declarations that are already checked: when the
nonempty proof exhibits the lower bound itself as its witness, the least
witness is that bound.  Minimality then follows from the checked
irreflexivity of the order, and the predicate evidence is taken from the
nonempty witness without re-proving it.

Any other witness is refused.  In particular the adapter never guesses a
decision procedure, never adds an axiom, and never inspects the target.  The
synthesized evidence is ordinary legacy syntax, so every step still goes
through the translator's checked rules and the native checker.
"""

from __future__ import annotations

from . import wire as w
from .translate import TranslationError

_BINDING_TERMS = frozenset({"forall", "exists"})


def _shift(node, amount, depth=0):
    """Shift the free variables of a legacy term by ``amount``."""
    if isinstance(node, list):
        return [_shift(item, amount, depth) for item in node]
    if not isinstance(node, dict):
        return node
    if node.get("tag") == "bound":
        index = node["index"]
        return {**node, "index": index + amount if index >= depth else index}
    if node.get("tag") in _BINDING_TERMS:
        return {**node, "body": _shift(node["body"], amount, depth + 1)}
    return {key: _shift(value, amount, depth) for key, value in node.items()}


def _replace(node, index, replacement, depth=0):
    """Replace the free variable ``index`` of a legacy term."""
    if isinstance(node, list):
        return [_replace(item, index, replacement, depth) for item in node]
    if not isinstance(node, dict):
        return node
    tag = node.get("tag")
    if tag == "bound":
        if node["index"] == index + depth:
            return _shift(replacement, depth)
        return node
    if tag in _BINDING_TERMS:
        return {**node, "body": _replace(node["body"], index, replacement, depth + 1)}
    return {key: _replace(value, index, replacement, depth) for key, value in node.items()}


def _predicate_at(predicate, extra, variable):
    """Place an open predicate in a context with ``extra`` more binders.

    ``predicate`` was written under its own binder, so its variable is index 0
    and its outer references start at 1.  The result substitutes the variable
    with ``variable`` (a bound-variable node in the target context) and keeps
    the outer references pointing at the same entries.
    """
    return _replace(_shift(predicate, extra), extra, variable)


def _witness(node):
    """Return the ``exists_intro`` node of a nonempty proof, or ``None``."""
    while node.get("tag") == "note":
        node = node["body"]
    if node.get("tag") == "exists_intro":
        return node
    return None


def least_handler(translator, node, scope):
    bound = node["bound"]
    nonempty = translator.proof(node["nonempty"], scope)
    predicate = node["predicate"]

    def ordered(left, right):
        return {"tag": "lt", "left": left, "right": right}

    def bounded(extra):
        return _shift(bound, extra)

    # The nonempty proposition is exactly ∃m. ¬(m < bound) ∧ P(m).  Compare
    # the body instantiated at the exhibited witness, because logical
    # conversion alone does not look inside predicate lambdas.
    expected = translator.term({
        "tag": "exists", "name": node["name"], "sort": "int",
        "body": {"tag": "and",
                 "left": {"tag": "not", "operand": ordered(
                     {"tag": "bound", "index": 0}, bounded(1))},
                 "right": _predicate_at(predicate, 0, {"tag": "bound", "index": 0})},
    }, scope)
    try:
        _, (domain, expected_predicate) = translator._family(
            expected.term, "Exists", 2)
        _, (actual_domain, actual_predicate) = translator._family(
            nonempty.type, "Exists", 2)
        if domain != actual_domain:
            raise TranslationError("different existential domains")
        lower = translator.term(bound, scope)
        if (w.instantiate(expected_predicate["body"], lower.term)
                != w.instantiate(actual_predicate["body"], lower.term)):
            raise TranslationError("different nonempty membership")
    except TranslationError as error:
        raise TranslationError("least element requires a nonempty witness") from error

    inner = _witness(node["nonempty"])
    if inner is None:
        raise TranslationError("no checked native least provider for this witness")
    exhibited = translator.term(inner["witness"], scope)
    lower = translator.term(bound, scope)
    if exhibited.level != lower.level or exhibited.term != lower.term:
        raise TranslationError("no checked native least provider for this witness")

    witness = {"tag": "bound", "index": 0}
    minimum = {"tag": "bound", "index": 0}
    earlier = {"tag": "bound", "index": 1}
    conclusion = {
        "tag": "exists", "name": node["name"], "sort": "int",
        "body": {"tag": "and",
                 "left": {"tag": "and",
                          "left": {"tag": "not", "operand": ordered(witness, bounded(1))},
                          "right": _predicate_at(predicate, 0, witness)},
                 "right": {"tag": "forall", "name": "minimum", "sort": "int",
                           "body": {"tag": "implies",
                                    "left": {"tag": "and",
                                             "left": {"tag": "not", "operand": ordered(
                                                 minimum, bounded(2))},
                                             "right": ordered(minimum, earlier)},
                                    "right": {"tag": "not", "operand": _predicate_at(
                                        predicate, 1, minimum)}}}},
    }

    membership = {
        "tag": "and_intro",
        "left": {"tag": "not_intro", "proof": {
            "tag": "implies_intro", "binder": "back",
            "premise": ordered(bound, bound),
            "body": {"tag": "not_elim",
                     "negation": {"tag": "core_law", "id": "lt_irrefl", "args": [bound]},
                     "premise": {"tag": "hyp_ref", "binder": "back"}}}},
        "right": {"tag": "and_elim_r", "proof": inner["proof"]},
    }
    minimality = {
        "tag": "forall_intro", "name": "minimum", "sort": "int",
        "body": {"tag": "implies_intro", "binder": "minimum",
                 "premise": {"tag": "and",
                             "left": {"tag": "not", "operand": ordered(
                                 minimum, bounded(1))},
                             "right": ordered(minimum, bounded(1))},
                 "body": {"tag": "ex_falso",
                          "proof": {"tag": "not_elim",
                                    "negation": {"tag": "and_elim_l",
                                                 "proof": {"tag": "hyp_ref",
                                                           "binder": "minimum"}},
                                    "premise": {"tag": "and_elim_r",
                                                "proof": {"tag": "hyp_ref",
                                                          "binder": "minimum"}}},
                          "conclusion": {"tag": "not", "operand": _predicate_at(
                              predicate, 1, {"tag": "bound", "index": 0})}}},
    }
    evidence = {
        "tag": "exists_intro", "goal": conclusion, "witness": bound,
        "proof": {"tag": "and_intro", "left": membership, "right": minimality},
    }
    return translator.proof(evidence, scope)
