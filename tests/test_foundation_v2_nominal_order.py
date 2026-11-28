"""Native checks of the isolated nominal order experiment."""

import pytest

from logos.foundation_v2.arithmetic import (
    _INT, _NAT, _app, _nat_literal, _arithmetic_declarations, _arrow, _int_literal, _lambda,
    _pi, _required_declarations, _succ, _theorem,
)
from logos.foundation_v2.arithmetic_order_nominal import _nominal_order_declarations
from logos.foundation_v2.arithmetic_step import _step_declarations

from tests.test_foundation_v2_math import _logic_fixture, _replay


def _registry():
    declarations = _logic_fixture()
    for block in declarations:
        if block["id"] == "logic.Exists.0.0":
            block["eliminators"] = [{"id": "logic.Exists.0.0.elim.0", "sort": 0}]
    return declarations + _arithmetic_declarations() + _step_declarations() + _nominal_order_declarations()


def test_exact_path_predecessor(tmp_path):
    declarations = _required_declarations(_registry(), ["path_predecessor_lt"])
    target = declarations[-1]
    assert target["type"] == _pi(_INT, lambda k: _pi(_INT, lambda n: _arrow(
        _app("Int.lt", _app("Int.add", k, _int_literal(1)), n), _app("Int.lt", k, n),
    )))
    _replay(tmp_path, declarations[:-1], target)


@pytest.mark.parametrize("direction", ["toGap", "fromGap"])
def test_nominal_order_representation_theorem(tmp_path, direction):
    declarations = _required_declarations(_registry(), [f"Int.lt.{direction}"])
    target = declarations[-1]

    def claim(a, b):
        strict = _app("Int.lt", a, b)
        gap = _app("logic.Exists.0.0", _NAT, _lambda(_NAT, lambda n: _app(
            "logic.Eq.0", _INT, _app("Int.advance", _succ(n), a), b,
        )))
        return _arrow(strict, gap) if direction == "toGap" else _arrow(gap, strict)

    assert target["type"] == _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b)))
    _replay(tmp_path, declarations[:-1], target)


@pytest.mark.parametrize("lo,hi", [(-3, -2), (-1, 0), (0, 1), (7, 8), (-9, -8)])
def test_signed_successor_model(tmp_path, lo, hi):
    a, b = _int_literal(lo), _int_literal(hi)
    target = _theorem("Test.adjacent", _app("Int.lt", a, b), _app("Int.lt.next", a))
    declarations = _required_declarations(_registry(), ["Int.lt.next"])
    _replay(tmp_path, declarations, target)


def test_nominal_order_rejects_wrong_upper_endpoint(tmp_path):
    a, b = _int_literal(0), _int_literal(-1)
    target = _theorem("Test.adjacent", _app("Int.lt", a, b), _app("Int.lt.next", a))
    declarations = _required_declarations(_registry(), ["Int.lt.next"])
    _replay(tmp_path, declarations, target, expected_exit=1)


def test_nominal_order_contradiction_crossing_zero(tmp_path):
    from logos.foundation_v2.arithmetic import _global, _inductive
    from logos.foundation_v2.arithmetic_compact import _MAGNITUDE, _magnitude_literal
    from logos.foundation_v2.arithmetic_order_nominal import _nominal_nonnegative_declarations

    zero, negative = _int_literal(0), _int_literal(-1)
    false = _global("logic.False")
    true = _global("Test.true")

    from logos.foundation_v2.arithmetic import _universe, _definition
    is_positive = _definition(
        "Test.sign", _arrow(_INT, _universe()),
        _lambda(_INT, lambda n: _app(
            "Int.rec1", _lambda(_INT, lambda _: _universe()),
            _lambda(_MAGNITUDE, lambda _: true), _lambda(_MAGNITUDE, lambda _: false), n,
        )),
    )
    intro = _inductive("Test.true", [("Test.true.intro", (), ())])
    no_negative = _theorem(
        "Test.notZeroLtNegative",
        _arrow(_app("Int.lt", zero, negative), false),
        _lambda(_app("Int.lt", zero, negative), lambda behavior: _app(
            "Int.nonnegative.rec0",
            _lambda(_INT, lambda n: _lambda(_app("Int.nonnegative", n), lambda _: _app("Test.sign", n))),
            _lambda(_MAGNITUDE, lambda _: _global("Test.true.intro")),
            negative, _app("Int.lt.preservesNonnegative", zero, negative, behavior,
                           _app("Int.nonnegative.intro", _magnitude_literal(0))),
        )),
    )
    declarations = _required_declarations(
        _registry() + _nominal_nonnegative_declarations() + [intro, is_positive, no_negative],
        [no_negative["id"]],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_nominal_mixed_stamp_arithmetic_and_order(tmp_path):
    from tests.test_foundation_v2_math import _TRACE_STAMP

    stamp = _int_literal(_TRACE_STAMP)
    quotient, upper = _int_literal(-3), _int_literal(2)
    division = _app("Int.div", _int_literal(-7), _int_literal(3))
    eq = "logic.Eq.0"
    and_ = "logic.And.0.0"
    stamp_eq = _app(eq, _INT, stamp, stamp)
    division_eq = _app(eq, _INT, division, quotient)
    order = _app("Int.lt", quotient, upper)
    order_proof = _app("Int.lt.advance", _nat_literal(4), quotient)
    part = _app(and_, division_eq, order)

    proof = _app(
        f"{and_}.intro", stamp_eq, part, _app(f"{eq}.refl", _INT, stamp),
        _app(f"{and_}.intro", division_eq, order, _app(f"{eq}.refl", _INT, quotient), order_proof),
    )
    roots = (f"{and_}.intro", f"{eq}.refl", "Int.div", "Int.lt.advance")
    declarations = _required_declarations(_registry(), roots)
    _replay(tmp_path, declarations, _theorem("Test.nominalMixed", _app(and_, stamp_eq, part), proof))
    mutation = _app(eq, _INT, stamp, _int_literal(_TRACE_STAMP + 1))
    _replay(
        tmp_path, declarations,
        _theorem("Test.nominalMixed", _app(and_, mutation, part), proof), expected_exit=1,
    )


def test_nominal_sorted_elimination_keeps_exact_signed_bounds(tmp_path):
    from logos.foundation_v2.sequence import _SEQ, _sequence_declarations

    declarations = _required_declarations(_registry() + _sequence_declarations(), ["sorted_elim"])
    target = declarations[-1]

    def claim(xs, i, j):
        return _arrow(_app("Seq.sorted", xs), _arrow(
            _app("Int.le", _int_literal(0), i),
            _arrow(_app("Int.le", i, j), _arrow(
                _app("Int.lt", j, _app("Seq.len", xs)),
                _app("Int.le", _app("Seq.nth", xs, i), _app("Seq.nth", xs, j)),
            )),
        ))

    assert target["type"] == _pi(_SEQ, lambda xs: _pi(_INT, lambda i: _pi(_INT, lambda j: claim(xs, i, j))))
    _replay(tmp_path, declarations[:-1], target)


@pytest.mark.parametrize("direction", ["toCases", "fromCases"])
def test_nominal_nonstrict_order_representation_theorem(tmp_path, direction):
    declarations = _required_declarations(_registry(), [f"Int.le.{direction}"])
    target = declarations[-1]

    def claim(a, b):
        nonstrict = _app("Int.le", a, b)
        cases = _app("logic.Or.0.0", _app("logic.Eq.0", _INT, a, b), _app("Int.lt", a, b))
        return _arrow(nonstrict, cases) if direction == "toCases" else _arrow(cases, nonstrict)

    assert target["type"] == _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b)))
    _replay(tmp_path, declarations[:-1], target)


@pytest.mark.parametrize("target", ["Positive.predSucc", "Int.zeroLeNonnegative", "Int.negSuccLtZero"])
def test_nominal_sign_lemmas(tmp_path, target):
    from logos.foundation_v2.arithmetic_equality import _equality_declarations
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_order_nominal import _nominal_nonnegative_declarations
    from logos.foundation_v2.arithmetic_order_nominal_zero import _nominal_zero_declarations

    declarations = _required_declarations(
        _registry() + _equality_declarations() + _magnitude_induction_declarations()
        + _nominal_nonnegative_declarations() + _nominal_zero_declarations(), [target],
    )
    assert declarations[-1]["id"] == target
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("target", ["not_lt_zero_le", "zero_le_not_lt", "zero_le_add_one", "Int.inductFromZero"])
def test_nominal_path_adapters(tmp_path, target):
    from logos.foundation_v2.arithmetic_equality import _equality_declarations
    from logos.foundation_v2.arithmetic_induction import (
        _magnitude_induction_declarations, _signed_induction_declarations,
    )
    from logos.foundation_v2.arithmetic_order_dual import _zero_order_declarations
    from logos.foundation_v2.arithmetic_order_nominal import _nominal_nonnegative_declarations
    from logos.foundation_v2.arithmetic_order_nominal_zero import _nominal_path_declarations

    declarations = _required_declarations(
        _registry() + _equality_declarations() + _magnitude_induction_declarations()
        + _nominal_nonnegative_declarations() + _nominal_path_declarations(), [target],
    )
    original = {d["id"]: d for d in _signed_induction_declarations() + _zero_order_declarations()}
    assert declarations[-1]["id"] == target
    assert declarations[-1]["type"] == original[target]["type"]
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("law,first,second,result", [
    ("lt_trans", "lt", "lt", "lt"),
    ("le_lt_trans", "le", "lt", "lt"),
    ("lt_le_trans", "lt", "le", "lt"),
    ("le_trans", "le", "le", "le"),
])
def test_nominal_universal_transitivity(tmp_path, law, first, second, result):
    from logos.foundation_v2.arithmetic_order_nominal_laws import _nominal_linear_declarations

    declarations = _required_declarations(_registry() + _nominal_linear_declarations(), [law])
    expected = _pi(_INT, lambda a: _pi(_INT, lambda b: _pi(_INT, lambda c: _arrow(
        _app(f"Int.{first}", a, b), _arrow(_app(f"Int.{second}", b, c), _app(f"Int.{result}", a, c)),
    ))))
    assert declarations[-1]["id"] == law
    assert declarations[-1]["type"] == expected
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("law", ["sorted_lower", "sorted_upper"])
def test_nominal_sorted_cut_is_universal(tmp_path, law):
    from logos.foundation_v2.arithmetic_order_nominal_laws import _nominal_linear_declarations
    from logos.foundation_v2.sequence import _SEQ, _sequence_declarations
    from logos.foundation_v2.sequence_nominal_laws import _nominal_sorted_declarations

    declarations = _required_declarations(
        _registry() + _nominal_linear_declarations() + _sequence_declarations()
        + _nominal_sorted_declarations(), [law],
    )

    def claim(xs, i, j, t):
        lo = _app("Seq.nth", xs, i)
        hi = _app("Seq.nth", xs, j)
        if law == "sorted_lower":
            premise, conclusion = _app("Int.lt", hi, t), _app("Int.lt", lo, t)
        else:
            premise, conclusion = _app("Int.lt", t, lo), _app("Int.lt", t, hi)
        return _arrow(_app("Seq.sorted", xs), _arrow(
            _app("Int.le", _int_literal(0), i),
            _arrow(_app("Int.le", i, j), _arrow(
                _app("Int.lt", j, _app("Seq.len", xs)), _arrow(premise, conclusion),
            )),
        ))

    expected = _pi(_SEQ, lambda xs: _pi(_INT, lambda i: _pi(
        _INT, lambda j: _pi(_INT, lambda t: claim(xs, i, j, t)),
    )))
    assert declarations[-1]["id"] == law
    assert declarations[-1]["type"] == expected
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("symbol,nominal,computational", [
    ("Int.lt.fromComputationalZero", "Int.lt", "Int.computationalLt"),
    ("Int.lt.toComputationalZero", "Int.lt", "Int.computationalLt"),
    ("Int.le.fromComputationalZero", "Int.le", "Int.computationalLe"),
    ("Int.le.toComputationalZero", "Int.le", "Int.computationalLe"),
])
def test_nominal_computational_equivalence_at_zero(tmp_path, symbol, nominal, computational):
    from logos.foundation_v2.arithmetic_equality import _equality_declarations
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_order_nominal import _nominal_nonnegative_declarations
    from logos.foundation_v2.arithmetic_order_nominal_bridge import _nominal_zero_bridge_declarations
    from logos.foundation_v2.arithmetic_order_nominal_zero import _nominal_path_declarations

    declarations = _required_declarations(
        _registry() + _equality_declarations() + _magnitude_induction_declarations()
        + _nominal_nonnegative_declarations() + _nominal_path_declarations()
        + _nominal_zero_bridge_declarations(), [symbol],
    )
    zero = _int_literal(0)

    def claim(n):
        args = (n, zero) if nominal == "Int.lt" else (zero, n)
        old, new = _app(computational, *args), _app(nominal, *args)
        return _arrow(old, new) if ".from" in symbol else _arrow(new, old)

    assert declarations[-1]["id"] == symbol
    assert declarations[-1]["type"] == _pi(_INT, claim)
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_open_addition_congruence_from_frozen_row_30(tmp_path):
    from logos.foundation_v2.arithmetic_order_nominal import _eq, _refl, _transport

    def variables(make, continuation):
        return make(_INT, lambda a: make(_INT, lambda b: make(_INT, lambda c: continuation(a, b, c))))

    def claim(a, b, c):
        return _arrow(_eq(_INT, a, b), _eq(_INT, _app("Int.add", a, c), _app("Int.add", b, c)))

    fn = _arrow(_INT, _INT)

    def generic_type(f):
        return _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(
            _eq(_INT, a, b), _eq(_INT, _app(f, a), _app(f, b)),
        )))

    def generic_proof(f):
        return _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _eq(_INT, a, b), lambda equality: _transport(
                _INT, a, b, equality,
                lambda x: _eq(_INT, _app(f, a), _app(f, x)), _refl(_INT, _app(f, a)),
            ),
        )))

    generic = _theorem("Test.genericCongruence", _pi(fn, generic_type), _lambda(fn, generic_proof))

    def proof(a, b, c):
        return _app("Test.genericCongruence", _lambda(_INT, lambda x: _app("Int.add", x, c)), a, b)

    declarations = _required_declarations(_registry() + [generic], ["Test.genericCongruence", "Int.add"])
    target = _theorem("Test.openAddCongruence", variables(_pi, claim), variables(_lambda, proof))
    _replay(tmp_path, declarations, target)


def test_nominal_nonnegative_trichotomy(tmp_path):
    from logos.foundation_v2.arithmetic_compact import _MAGNITUDE
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_order_nominal_trichotomy import _nominal_nonnegative_trichotomy_declarations
    from logos.foundation_v2.arithmetic_order_nominal_zero import _nominal_path_declarations

    declarations = _required_declarations(
        _registry() + _magnitude_induction_declarations() + _nominal_path_declarations()
        + _nominal_nonnegative_trichotomy_declarations(), ["Int.nonnegativeTrichotomy"],
    )

    def claim(a, b):
        x, y = _app("Int.nonneg", a), _app("Int.nonneg", b)
        return _app("logic.Or.0.0", _app("Int.lt", x, y), _app(
            "logic.Or.0.0", _app("logic.Eq.0", _INT, x, y), _app("Int.lt", y, x),
        ))

    assert declarations[-1]["type"] == _pi(_MAGNITUDE, lambda a: _pi(_MAGNITUDE, lambda b: claim(a, b)))
    _replay(tmp_path, declarations[:-1], declarations[-1])



def test_nominal_signed_trichotomy_keeps_the_exact_legacy_type(tmp_path):
    from logos.foundation_v2.arithmetic_equality import _equality_declarations
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_order_nominal import _nominal_nonnegative_declarations
    from logos.foundation_v2.arithmetic_order_nominal_laws import _nominal_linear_declarations
    from logos.foundation_v2.arithmetic_order_nominal_trichotomy import _nominal_trichotomy_declarations
    from logos.foundation_v2.arithmetic_order_nominal_zero import _nominal_path_declarations

    declarations = _required_declarations(
        _registry() + _equality_declarations() + _magnitude_induction_declarations()
        + _nominal_nonnegative_declarations() + _nominal_path_declarations()
        + _nominal_linear_declarations() + _nominal_trichotomy_declarations(), ["lt_trichotomy"],
    )

    def claim(x, y):
        return _app("logic.Or.0.0", _app("Int.lt", x, y), _app(
            "logic.Or.0.0", _app("logic.Eq.0", _INT, x, y), _app("Int.lt", y, x),
        ))

    assert declarations[-1]["id"] == "lt_trichotomy"
    assert declarations[-1]["type"] == _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b)))
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("law", ["le_refl", "lt_to_le", "lt_irrefl", "lt_neq", "le_antisymm", "le_total", "not_lt_le"])
def test_nominal_canonical_order_laws(tmp_path, law):
    from logos.foundation_v2.arithmetic import _global
    from logos.foundation_v2.arithmetic_equality import _equality_declarations
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_order_nominal import _nominal_nonnegative_declarations
    from logos.foundation_v2.arithmetic_order_nominal_laws import (
        _nominal_canonical_order_declarations, _nominal_linear_declarations,
    )
    from logos.foundation_v2.arithmetic_order_nominal_trichotomy import _nominal_trichotomy_declarations
    from logos.foundation_v2.arithmetic_order_nominal_zero import _nominal_path_declarations

    declarations = _required_declarations(
        _registry() + _equality_declarations() + _magnitude_induction_declarations()
        + _nominal_nonnegative_declarations() + _nominal_path_declarations()
        + _nominal_linear_declarations() + _nominal_trichotomy_declarations()
        + _nominal_canonical_order_declarations(), [law],
    )
    false = _global("logic.False")

    def le(a, b):
        return _app("Int.le", a, b)

    def lt(a, b):
        return _app("Int.lt", a, b)

    def eq(a, b):
        return _app("logic.Eq.0", _INT, a, b)

    claims = {
        "le_refl": _pi(_INT, lambda a: le(a, a)),
        "lt_to_le": _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(lt(a, b), le(a, b)))),
        "lt_irrefl": _pi(_INT, lambda a: _arrow(lt(a, a), false)),
        "lt_neq": _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(lt(a, b), _arrow(eq(a, b), false)))),
        "le_antisymm": _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(le(a, b), _arrow(le(b, a), eq(a, b))))),
        "le_total": _pi(_INT, lambda a: _pi(_INT, lambda b: _app("logic.Or.0.0", le(a, b), le(b, a)))),
        "not_lt_le": _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_arrow(lt(a, b), false), le(b, a)))),
    }
    assert declarations[-1]["id"] == law
    assert declarations[-1]["type"] == claims[law]
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("law", ["lt_succ_le", "lt_succ_fwd", "lt_add_one_le", "Int.le.ltSuccessor", "Int.lt.unshiftBoth"])
def test_nominal_successor_laws(tmp_path, law):
    from logos.foundation_v2.arithmetic_equality import _equality_declarations
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_order_nominal import _nominal_nonnegative_declarations
    from logos.foundation_v2.arithmetic_order_nominal_laws import (
        _nominal_canonical_order_declarations, _nominal_linear_declarations,
    )
    from logos.foundation_v2.arithmetic_order_nominal_step import _nominal_step_declarations
    from logos.foundation_v2.arithmetic_order_nominal_trichotomy import _nominal_trichotomy_declarations
    from logos.foundation_v2.arithmetic_order_nominal_zero import _nominal_path_declarations

    declarations = _required_declarations(
        _registry() + _equality_declarations() + _magnitude_induction_declarations()
        + _nominal_nonnegative_declarations() + _nominal_path_declarations()
        + _nominal_linear_declarations() + _nominal_trichotomy_declarations()
        + _nominal_canonical_order_declarations()
        + _nominal_step_declarations(), [law],
    )
    lt = lambda a, b: _app("Int.lt", a, b)
    successor = lambda a: _app("Int.add", a, _int_literal(1))
    claims = {
        "Int.lt.unshiftBoth": lambda a, b: _arrow(lt(_app("Int.succ", a), _app("Int.succ", b)), lt(a, b)),
        "Int.le.ltSuccessor": lambda a, b: _arrow(_app("Int.le", a, b), lt(a, successor(b))),
        "lt_add_one_le": lambda a, b: _arrow(lt(a, successor(b)), _app("Int.le", a, b)),
        "lt_succ_le": lambda a, b: _arrow(lt(a, b), _app("Int.le", successor(a), b)),
        "lt_succ_fwd": lambda a, b: _arrow(lt(a, successor(b)), _arrow(lt(b, a), _app("logic.False"))),
    }
    assert declarations[-1]["type"] == _pi(_INT, lambda a: _pi(_INT, lambda b: claims[law](a, b)))
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("direction", ["to", "from"])
@pytest.mark.parametrize("sign", ["NaturalNumerals", "NegativeNumerals", "SignedNumeral"])
def test_nominal_and_structural_order_agree_on_natural_numerals(tmp_path, direction, sign):
    from logos.foundation_v2.arithmetic_equality import _equality_declarations
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_least import _bounded_least_declarations
    from logos.foundation_v2.arithmetic_order import _order_declarations
    from logos.foundation_v2.arithmetic_numeral import _signed_numeral_declarations, _signed_numeral_order_declarations
    from logos.foundation_v2.arithmetic_order_nominal import _nominal_nonnegative_declarations
    from logos.foundation_v2.arithmetic_order_nominal_laws import _nominal_linear_declarations
    from logos.foundation_v2.arithmetic_order_nominal_naturals import (
        _nominal_natural_order_declarations, _nominal_negative_natural_order_declarations,
        _nominal_signed_numeral_order_declarations, _nominal_signed_numeral_weak_order_declarations,
    )
    from logos.foundation_v2.arithmetic_order_nominal_step import _nominal_step_declarations
    from logos.foundation_v2.arithmetic_order_nominal_trichotomy import _nominal_trichotomy_declarations
    from logos.foundation_v2.arithmetic_order_nominal_zero import _nominal_path_declarations

    units = _required_declarations(_order_declarations(), ["Order.unit", "Order.empty"])
    logic = _registry()
    for block in logic:
        if block["id"] == "logic.And.0.0":
            block["eliminators"] = [{"id": "logic.And.0.0.elim.0", "sort": 0}]
    declarations = _required_declarations(
        logic + units + _equality_declarations() + _magnitude_induction_declarations()
        + _bounded_least_declarations() + _nominal_nonnegative_declarations() + _nominal_path_declarations()
        + _nominal_linear_declarations() + _nominal_trichotomy_declarations()
        + _nominal_step_declarations() + _nominal_natural_order_declarations()
        + _nominal_negative_natural_order_declarations()
        + _signed_numeral_declarations() + _signed_numeral_order_declarations()
        + _nominal_signed_numeral_order_declarations() + _nominal_signed_numeral_weak_order_declarations(),
        [
            "Int.naturalFiniteCover" if sign == "FiniteCover" else
            "Int.le.toNaturalQuotientBound" if sign == "Quotient" else
            f"Int.le.{direction}SignedNumeral" if sign == "Weak" else f"Int.lt.{direction}{sign}"
        ],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("direction", ["from", "reflect"])
def test_nominal_weak_order_adapters(tmp_path, direction):
    from logos.foundation_v2.arithmetic_numeral import _signed_image_injective
    from logos.foundation_v2.arithmetic_order_nominal_naturals import _nominal_weak_reflection, _signed_order_direction

    if direction == "reflect":
        reflection = _nominal_weak_reflection()["type"]
        assert reflection["domain"] == _signed_image_injective()["type"]
        assert reflection["body"]["domain"] == _signed_order_direction(to_structural=True)["type"]
    test_nominal_and_structural_order_agree_on_natural_numerals(tmp_path, direction, "Weak")


def test_nominal_numeric_weak_order_gives_inclusive_quotient_bound(tmp_path):
    test_nominal_and_structural_order_agree_on_natural_numerals(tmp_path, "to", "Quotient")


def test_nominal_bound_and_representation_give_a_finite_cover(tmp_path):
    test_nominal_and_structural_order_agree_on_natural_numerals(tmp_path, "to", "FiniteCover")


@pytest.mark.parametrize("law", ["Int.inductFrom", "Int.inductFrom.1", "le_not_lt"])
def test_nominal_general_bound_induction_and_exclusion(tmp_path, law):
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_order_nominal import _nominal_nonnegative_declarations
    from logos.foundation_v2.arithmetic_order_nominal_induction import _nominal_signed_lower_bound_declarations
    from logos.foundation_v2.arithmetic_order_nominal_laws import (
        _nominal_canonical_order_declarations, _nominal_linear_declarations,
    )
    from logos.foundation_v2.arithmetic_order_nominal_trichotomy import _nominal_trichotomy_declarations
    from logos.foundation_v2.arithmetic_order_nominal_zero import _nominal_path_declarations

    declarations = _required_declarations(
        _registry() + _magnitude_induction_declarations() + _nominal_nonnegative_declarations()
        + _nominal_path_declarations() + _nominal_linear_declarations() + _nominal_trichotomy_declarations()
        + _nominal_canonical_order_declarations() + _nominal_signed_lower_bound_declarations(),
        [law],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("bound", [1, 2])
def test_nominal_frozen_literal_start_order(tmp_path, bound):
    from logos.foundation_v2.arithmetic_equality import _equality_declarations
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_order_nominal_induction import _nominal_literal_lower_bound_declarations
    from logos.foundation_v2.arithmetic_order_nominal_laws import _nominal_linear_declarations
    from logos.foundation_v2.arithmetic_order_nominal_zero import _nominal_path_declarations

    law = f"Int.le{bound}OfNoLt"
    declarations = _required_declarations(
        _registry() + _equality_declarations() + _magnitude_induction_declarations()
        + _nominal_path_declarations() + _nominal_linear_declarations()
        + _nominal_literal_lower_bound_declarations(), [law],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("root", ["Int.boundedLeast", "Int.leastFromOneWhenBounded"])
def test_nominal_signed_bounded_least_uses_an_explicit_decision(tmp_path, root):
    from logos.foundation_v2.arithmetic_equality import _equality_declarations
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_order_nominal import _nominal_nonnegative_declarations
    from logos.foundation_v2.arithmetic_order_nominal_induction import (
        _nominal_literal_lower_bound_declarations, _nominal_signed_lower_bound_declarations,
    )
    from logos.foundation_v2.arithmetic_order_nominal_laws import (
        _nominal_canonical_order_declarations, _nominal_linear_declarations,
    )
    from logos.foundation_v2.arithmetic_order_nominal_least import _nominal_bounded_least_declarations
    from logos.foundation_v2.arithmetic_order_nominal_step import _nominal_step_declarations
    from logos.foundation_v2.arithmetic_order_nominal_trichotomy import _nominal_trichotomy_declarations
    from logos.foundation_v2.arithmetic_order_nominal_zero import _nominal_path_declarations

    logic = _registry()
    for block in logic:
        if block["id"] == "logic.And.0.0":
            block["eliminators"] = [{"id": "logic.And.0.0.elim.0", "sort": 0}]
    declarations = _required_declarations(
        logic + _equality_declarations() + _magnitude_induction_declarations()
        + _nominal_nonnegative_declarations() + _nominal_path_declarations()
        + _nominal_linear_declarations() + _nominal_trichotomy_declarations()
        + _nominal_canonical_order_declarations() + _nominal_signed_lower_bound_declarations()
        + _nominal_step_declarations() + _nominal_literal_lower_bound_declarations()
        + _nominal_bounded_least_declarations(), [root],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])
