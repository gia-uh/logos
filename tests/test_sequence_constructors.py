"""Check generic sequence laws through the installed Rust verifier."""
import shutil
import subprocess

import pytest

import logos
from logos import Int, Seq
from logos.sequence import _concat, _singleton, _slice, _slice_bounds, length, nth


@logos.theorem
def append_length(xs: Seq, value: Int):
    return length(_concat(xs, _singleton(value))) == length(xs) + length(_singleton(value))


@append_length.proof
def prove_append_length(p, xs, value):
    return p.order("seq_concat_len", xs, _singleton(value))


@logos.theorem
def slice_element(xs: Seq, lo: Int, hi: Int, index: Int):
    inside = (0 <= index) & (index < hi - lo)
    return logos.chain(_slice_bounds(xs, lo, hi), inside, nth(_slice(xs, lo, hi), index) == nth(xs, lo + index))


@slice_element.proof
def prove_slice_element(p, xs, lo, hi, index):
    bounds = p.assume(_slice_bounds(xs, lo, hi))
    inside = p.assume((0 <= index) & (index < hi - lo))
    return p.order("seq_slice_at", xs, lo, hi, index, using=[bounds, inside])


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize("theorem", [append_length, slice_element])
def test_sequence_laws_replay_strictly(tmp_path, theorem):
    path = tmp_path / "sequence.logos"
    theorem.check()
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], check=True, capture_output=True, text=True)
    assert "Verified with 0 custom axioms" in checked.stdout


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
def test_interval_fold_is_derived_by_induction(tmp_path):
    from logos._prefix_fold import _constant_interval

    _, theorem = _constant_interval(lambda value, threshold: value - threshold, name="difference_sum", increment=1)
    theorem.check()
    path = tmp_path / "interval.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], check=True, capture_output=True, text=True)
    assert "Verified with 0 custom axioms" in checked.stdout


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize(("factor", "from_left"), [(1, True), (2, False)])
def test_distinct_cross_comparators_have_checked_cut_ranks(tmp_path, factor, from_left):
    from logos._cross_rank import _cut_rank

    _, theorem = _cut_rank(factor=factor, from_left=from_left)
    theorem.check()
    path = tmp_path / "cut-rank.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], check=True, capture_output=True, text=True)
    assert "Verified with 0 custom axioms" in checked.stdout


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
def test_weighted_fold_additivity_is_derived_by_induction(tmp_path):
    from logos._concat_fold import _concat_lemmas
    from logos._prefix_fold import _constant_interval

    total, _ = _constant_interval(lambda value, threshold: value - threshold, name="difference_sum", increment=1)
    _, theorem = _concat_lemmas(total)
    theorem.check()
    path = tmp_path / "concat-fold.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], check=True, capture_output=True, text=True)
    assert "Verified with 0 custom axioms" in checked.stdout


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
def test_weighted_fold_slice_is_derived_by_induction(tmp_path):
    from logos._prefix_fold import _constant_interval
    from logos._slice_fold import _slice_lemmas

    total, _ = _constant_interval(lambda value, threshold: value - threshold, name="difference_sum", increment=1)
    _, theorem = _slice_lemmas(total)
    theorem.check()
    path = tmp_path / "slice-fold.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], check=True, capture_output=True, text=True)
    assert "Verified with 0 custom axioms" in checked.stdout


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
@pytest.mark.parametrize(("factor", "from_left"), [(1, True), (2, False)])
def test_sorted_boundary_derives_cross_rank(tmp_path, factor, from_left):
    from logos._sorted_cut import _sorted_cut

    _, theorem = _sorted_cut(factor=factor, from_left=from_left)
    theorem.check()
    path = tmp_path / "sorted-cut.logos"
    logos.export_proof(theorem, path)
    checked = subprocess.run(["logos", "check", "--strict", path], check=True, capture_output=True, text=True)
    assert "Verified with 0 custom axioms" in checked.stdout


@pytest.mark.skipif(shutil.which("logos") is None, reason="install the Rust checker")
def test_complete_weighted_constructor_equations_replay(tmp_path):
    from logos._concat_fold import _full_concat_lemma
    from logos._element_fold import _element_lemmas
    from logos._prefix_fold import _constant_interval

    weight = lambda value, threshold: value - threshold
    total, _ = _constant_interval(weight, name="difference_sum", increment=1)
    for theorem in (*_element_lemmas(total, weight), _full_concat_lemma(total)):
        theorem.check()
        path = tmp_path / f"{theorem.name}.logos"
        logos.export_proof(theorem, path)
        checked = subprocess.run(["logos", "check", "--strict", path], check=True, capture_output=True, text=True)
        assert "Verified with 0 custom axioms" in checked.stdout
