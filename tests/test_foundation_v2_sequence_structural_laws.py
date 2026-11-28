"""Strict native replay of the structural sequence laws over open inputs."""

import pytest

from logos.foundation_v2.arithmetic import _arithmetic_declarations, _required_declarations
from logos.foundation_v2.arithmetic_step import _step_declarations
from logos.foundation_v2.sequence import _sequence_declarations, _sequence_step_declarations
from logos.foundation_v2.sequence_structural_laws import _sequence_structural_law_declarations
from tests.test_foundation_v2_math import _logic_fixture, _replay


@pytest.mark.parametrize("law", ["Seq.concatMagnitudeLength", "Seq.concatNthAdvance", "Seq.takeDrop"])
def test_structural_sequence_law(tmp_path, law):
    declarations = (
        _logic_fixture() + _arithmetic_declarations() + _step_declarations() + _sequence_declarations()
        + _sequence_step_declarations() + _sequence_structural_law_declarations()
    )
    *dependencies, target = _required_declarations(declarations, (law,))
    assert target["id"] == law
    _replay(tmp_path, dependencies, target)
