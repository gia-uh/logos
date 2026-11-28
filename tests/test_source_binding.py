"""Closed source extraction for counting program proofs."""
from pathlib import Path

import pytest

from logos._source_binding import _read_binding
from logos.contracts import LogosContractError


SOURCE = Path(__file__).parent / "fixtures" / "source_binding" / "counting.py"


@pytest.mark.parametrize(
    ("entry", "definitions"),
    [
        ("savings_pairs", ("savings_pairs",)),
        ("panel_pairs", ("panel_pairs",)),
        ("savings_merge", ("savings_merge", "sorted_savings", "combine_savings")),
        ("panel_merge", ("panel_merge", "panel_merge.visit")),
    ],
)
def test_resolves_transitive_and_lexical_helpers(entry, definitions):
    binding = _read_binding(SOURCE, entry)
    assert tuple(fn.qualified_name for fn in binding.functions) == definitions
    if len(definitions) > 1:
        assert [name for _, _, name in binding.functions[1].calls].count(definitions[1]) == 2


def test_mutation_to_a_transitive_helper_changes_the_binding(tmp_path):
    path = tmp_path / "counting.py"
    text = SOURCE.read_text()
    path.write_text(text)
    first = _read_binding(path, "savings_merge")
    path.write_text(text.replace("across += len(left) - i", "across += 1"))
    second = _read_binding(path, "savings_merge")
    assert first.digest != second.digest
    assert first._canonical()[:-1] == second._canonical()[:-1]
    assert first._canonical()[-1] != second._canonical()[-1]


@pytest.mark.parametrize(
    ("source", "message"),
    [
        ("def hidden(x=activate()): pass\ndef entry(xs): return 0\n", "without defaults"),
        ("def entry(xs):\n    len = xs\n    return len(xs)\n", "restricted names are rebound"),
        ("def entry(xs):\n    def helper(ys): return len(xs)\n    return helper(xs)\n", "free value 'xs'"),
        ("def entry(xs):\n    def helper(ys): return 0\n    helper = xs\n    return helper(xs)\n", "restricted names are rebound"),
        ("len = None\ndef entry(xs): return len(xs)\n", "may only declare plain functions"),
    ],
)
def test_refuses_unmodeled_global_and_closure_bindings(tmp_path, source, message):
    path = tmp_path / "entry.py"
    path.write_text(source)
    with pytest.raises(LogosContractError, match=message):
        _read_binding(path, "entry")
