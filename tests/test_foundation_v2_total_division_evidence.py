"""Source-evidence regressions for the total division sign law.

The compact wire division is total, so a non-negative numerator and a
non-negative denominator really do imply a non-negative quotient.  That does
not make every archived ``div_nonneg`` step valid: the archived step claims a
*strict* ``0 < divisor`` premise.  The total law may replace that step only for
the one frozen ``adapt`` occurrence, after the exact node and its binder
context have been matched.  A guessed strict premise must still be refused by
the generic and public program elaborators.
"""

import json

import pytest

from logos.foundation_v2.program_evidence import (
    _TotalDivisionReplay, _canonical_node, _program_translator,
)
from logos.foundation_v2.programs_translation import _elaborate_program_input
from logos.foundation_v2.translate import TranslationError


_ZERO = {"tag": "int", "value": "0"}


def _bound(index):
    return {"tag": "bound", "index": index}


def _le(left, right):
    return {"tag": "le", "left": left, "right": right}


def _lt(left, right):
    return {"tag": "lt", "left": left, "right": right}


def _add(left, right):
    return {"tag": "add", "left": left, "right": right}


def _div(left, right):
    return {"tag": "div", "left": left, "right": right}


def _law(*arguments):
    return {"tag": "core_law", "id": "div_nonneg", "args": list(arguments)}


def _ref(binder):
    return {"tag": "hyp_ref", "binder": binder}


def _linear(conclusion, terms):
    return {"tag": "linear", "conclusion": conclusion, "terms": terms}


def _apply(implication, premise):
    return {"tag": "implies_elim", "implication": implication, "premise": premise}


def _artifact(name, target, proof):
    return json.dumps({
        "format": "logos-proof-v1", "theory": "logos-core-v1", "name": name,
        "declarations": [], "custom_axioms": [], "lemmas": [],
        "target": target, "proof": proof,
    }, separators=(",", ":")).encode()


def _zero_offset():
    """``0 <= x`` is guessed to imply ``0 < x + 0``; false at ``x = 0``."""
    x = _bound(0)
    denominator = _add(x, _ZERO)
    step = _apply(
        _apply(_law(x, denominator), _ref("h")),
        _linear(_lt(_ZERO, denominator), [{"binder": "h", "coefficient": "1"}]),
    )
    target = {
        "tag": "forall", "name": "x", "sort": "int",
        "body": {"tag": "implies", "left": _le(_ZERO, x),
                 "right": _le(_ZERO, _div(x, denominator))},
    }
    proof = {
        "tag": "forall_intro", "name": "x", "sort": "int",
        "body": {"tag": "implies_intro", "binder": "h", "premise": _le(_ZERO, x),
                 "body": step},
    }
    return _artifact("zero_offset", target, proof)


def _two_nonnegative_addends():
    """``0 <= x`` and ``0 <= y`` are guessed to give ``0 < x + y``.

    Both addends can be zero at once, so the strict claim is false.
    """
    x, y = _bound(1), _bound(0)
    denominator = _add(x, y)
    step = _apply(
        _apply(_law(x, denominator), _ref("hx")),
        _linear(_lt(_ZERO, denominator), [
            {"binder": "hx", "coefficient": "1"},
            {"binder": "hy", "coefficient": "1"},
        ]),
    )
    target = {
        "tag": "forall", "name": "x", "sort": "int",
        "body": {"tag": "forall", "name": "y", "sort": "int", "body": {
            "tag": "implies", "left": _le(_ZERO, x), "right": {
                "tag": "implies", "left": _le(_ZERO, y),
                "right": _le(_ZERO, _div(x, denominator)),
            },
        }},
    }
    proof = {
        "tag": "forall_intro", "name": "x", "sort": "int",
        "body": {"tag": "forall_intro", "name": "y", "sort": "int", "body": {
            "tag": "implies_intro", "binder": "hx", "premise": _le(_ZERO, x), "body": {
                "tag": "implies_intro", "binder": "hy", "premise": _le(_ZERO, y),
                "body": step,
            },
        }},
    }
    return _artifact("two_nonnegative_addends", target, proof)


def _unrelated_witness():
    """A second ``0 <= x`` binds the step that claims ``0 < x + 0``.

    The cited witness is unrelated to the strict step; it proves only the
    non-strict version, so it cannot justify the claimed strict premise.
    """
    x = _bound(0)
    denominator = _add(x, _ZERO)
    step = _apply(
        _apply(_law(x, denominator), _ref("h")),
        _linear(_lt(_ZERO, denominator), [{"binder": "other", "coefficient": "1"}]),
    )
    target = {
        "tag": "forall", "name": "x", "sort": "int",
        "body": {"tag": "implies", "left": _le(_ZERO, x), "right": {
            "tag": "implies", "left": _le(_ZERO, x),
            "right": _le(_ZERO, _div(x, denominator)),
        }},
    }
    proof = {
        "tag": "forall_intro", "name": "x", "sort": "int",
        "body": {
            "tag": "implies_intro", "binder": "h", "premise": _le(_ZERO, x), "body": {
                "tag": "implies_intro", "binder": "other", "premise": _le(_ZERO, x),
                "body": step,
            },
        },
    }
    return _artifact("unrelated_witness", target, proof)


_GUESSED = [
    pytest.param(_zero_offset, id="zero-offset"),
    pytest.param(_two_nonnegative_addends, id="two-nonnegative-addends"),
    pytest.param(_unrelated_witness, id="unrelated-witness"),
]


@pytest.mark.parametrize("build", _GUESSED)
def test_generic_translator_refuses_a_guessed_strict_premise(build):
    with pytest.raises(TranslationError):
        _program_translator().translate(json.loads(build()))


@pytest.mark.parametrize("build", _GUESSED)
def test_public_program_elaboration_refuses_a_guessed_strict_premise(build):
    with pytest.raises(TranslationError):
        _elaborate_program_input(build(), "total-division-regression")


def test_opt_in_still_requires_the_exact_binder_context():
    # Even a caller that constructs the internal token cannot reuse the exact
    # node under a different binder context.
    proof = json.loads(_zero_offset())
    step = proof["proof"]["body"]["body"]
    assert step["tag"] == "implies_elim"
    policy = _TotalDivisionReplay(_canonical_node(step), ("int",), ("different",))
    with pytest.raises(TranslationError):
        _program_translator(total_division=policy).translate(proof)
