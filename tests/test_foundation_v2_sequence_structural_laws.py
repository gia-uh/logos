"""Strict native replay of the structural sequence laws over open inputs."""

import pytest

from logos.foundation_v2.arithmetic import (
    _app, _arithmetic_declarations, _arrow, _definition, _lambda, _required_declarations, _theorem, _universe,
)
from logos.foundation_v2.arithmetic_addition import _addition_declarations
from logos.foundation_v2.arithmetic_compact import _INT, _int_literal, _magnitude_literal
from logos.foundation_v2.arithmetic_induction import _eq
from logos.foundation_v2.arithmetic_order import _order_declarations
from logos.foundation_v2.arithmetic_step import _step_declarations
from logos.foundation_v2.sequence import (
    _seq_literal, _sequence_concat_boundary_declarations, _sequence_declarations, _sequence_step_declarations,
)
from logos.foundation_v2.sequence_structural_laws import _sequence_structural_law_declarations
from tests.test_foundation_v2_math import _logic_fixture, _replay


def _declarations():
    logic = _logic_fixture()
    for family in logic:
        if family["id"] == "logic.And.0.0":
            family["eliminators"] = [{"id": "logic.And.0.0.elim.0", "sort": 0}]
    universe = _universe()
    logic.append(_definition(
        "logic.Implies.0.0", _arrow(universe, _arrow(universe, universe)),
        _lambda(universe, lambda a: _lambda(universe, lambda b: _arrow(a, b))),
    ))
    return (
        logic + _arithmetic_declarations() + _addition_declarations() + _step_declarations()
        + _order_declarations() + _sequence_declarations() + _sequence_step_declarations()
        + _sequence_concat_boundary_declarations() + _sequence_structural_law_declarations()
    )


@pytest.mark.parametrize("law", [
    "Seq.advanceFold", "Seq.concatMagnitudeLength", "Seq.concatNthAdvance", "Seq.takeDrop", "Seq.dropNthAdvance",
    "Seq.concatLeftAtZero", "Seq.concatLengthLeftSingleton", "Seq.takeFullLength", "Seq.sliceLengthWhole",
])
def test_structural_sequence_law(tmp_path, law):
    *dependencies, target = _required_declarations(_declarations(), (law,))
    assert target["id"] == law
    _replay(tmp_path, dependencies, target)


@pytest.mark.parametrize("expected,exit_code", [(-11, 0), (-12, 1)])
def test_drop_offset_application(tmp_path, expected, exit_code):
    xs = _seq_literal([9, 8, -11, 3])
    target = _theorem(
        "Test.dropOffsetApplication",
        _eq(_INT, _app("Seq.nth", xs, _int_literal(2)), _int_literal(expected)),
        _app("Seq.dropNthAdvance", xs, _magnitude_literal(2), _magnitude_literal(0)),
    )
    dependencies = _required_declarations(_declarations(), ("Seq.dropNthAdvance",))
    _replay(tmp_path, dependencies, target, expected_exit=exit_code)


@pytest.mark.parametrize("suffix_length", [7, 8])
def test_singleton_concat_length_application(tmp_path, suffix_length):
    head = _int_literal(-3)
    suffix = _seq_literal([0] * suffix_length)
    target = _theorem(
        "Test.singletonConcatLengthApplication",
        _eq(
            _INT,
            _app("Seq.len", _app("Seq.concat", _app("Seq.singleton", head), suffix)),
            _int_literal(suffix_length + 1),
        ),
        _app("Seq.concatLengthLeftSingleton", head, suffix),
    )
    dependencies = _required_declarations(_declarations(), ("Seq.concatLengthLeftSingleton",))
    _replay(tmp_path, dependencies, target)
