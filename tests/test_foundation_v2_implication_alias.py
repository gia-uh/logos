"""Only the generated transparent implication alias may be unfolded for reuse.

The reuse optimization compares a legacy target against a provider theorem.
``logic.Implies`` is a generated transparent definition of ``A -> B``, but a
global that merely shares the name prefix is not that definition and must not be
rewritten.
"""

from logos.foundation_v2 import wire as w
from logos.foundation_v2.translate import (
    _canonical_implication_alias, _implication_aliases, _unfold_implication_alias,
)


def _canonical(domain_level=0, body_level=0):
    identifier = f"logic.Implies.{domain_level}.{body_level}"
    return {
        "kind": "definition",
        "id": identifier,
        "type": w.pi(
            w.universe(domain_level),
            w.pi(w.universe(body_level), w.universe(max(domain_level, body_level))),
        ),
        "body": w.lam(
            w.universe(domain_level),
            w.lam(w.universe(body_level), w.pi(w.var(1), w.var(1))),
        ),
    }


def _impostor(identifier="logic.Implies.9.9"):
    return {
        "kind": "definition",
        "id": identifier,
        "type": w.universe(0),
        "body": w.lam(w.universe(0), w.var(0)),
    }


def _apply(identifier, left, right):
    return w.app(w.app(w.global_(identifier), left), right)


def test_only_the_canonical_definition_is_an_alias():
    canonical = _canonical()
    impostor = _impostor()
    assert _canonical_implication_alias(canonical)
    assert not _canonical_implication_alias(impostor)
    assert _implication_aliases({canonical["id"]: canonical, impostor["id"]: impostor}) == {
        canonical["id"],
    }


def test_impostor_alias_is_not_unfolded():
    declarations = {_canonical()["id"]: _canonical(), _impostor()["id"]: _impostor()}
    aliases = _implication_aliases(declarations)
    left, right = w.global_("A"), w.global_("B")
    term = _apply(_impostor()["id"], left, right)
    assert _unfold_implication_alias(term, aliases) == term


def test_similar_name_is_not_unfolded():
    declarations = {_canonical()["id"]: _canonical()}
    aliases = _implication_aliases(declarations)
    term = _apply("logic.Implies.0.0.extra", w.global_("A"), w.global_("B"))
    assert _unfold_implication_alias(term, aliases) == term


def test_canonical_alias_unfolds_to_a_pi():
    declarations = {_canonical()["id"]: _canonical()}
    aliases = _implication_aliases(declarations)
    left, right = w.global_("A"), w.global_("B")
    unfolded = _unfold_implication_alias(_apply("logic.Implies.0.0", left, right), aliases)
    assert unfolded == {"tag": "pi", "domain": left, "body": w.lift(right, 1)}


def test_nested_binders_lift_the_alias_body():
    declarations = {_canonical()["id"]: _canonical()}
    aliases = _implication_aliases(declarations)
    inner = _apply("logic.Implies.0.0", w.var(0), w.var(0))
    unfolded = _unfold_implication_alias(w.pi(w.global_("A"), inner), aliases)
    assert unfolded == {
        "tag": "pi",
        "domain": w.global_("A"),
        "body": {"tag": "pi", "domain": w.var(0), "body": w.var(1)},
    }
