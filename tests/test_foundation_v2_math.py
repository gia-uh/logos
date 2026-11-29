"""Replay v2 mathematical definitions with an installed native checker."""

import json
import os
import shutil
import subprocess

import pytest

from logos.foundation_v2.arithmetic import (
    _INT, _app, _arithmetic_declarations, _inductive, _int_literal, _required_declarations, _theorem,
)
from logos.foundation_v2.arithmetic_compact import _integer_declarations
from logos.foundation_v2.arithmetic_compact import _int_literal as _compact_int
from logos.foundation_v2.arithmetic_order import _logic_order_declarations, _order_declarations
from logos.foundation_v2.sequence import _SEQ, _seq_literal, _sequence_declarations


def _replay(tmp_path, declarations, target, *, expected_exit=0):
    checker = os.environ.get("LOGOS_FOUNDATION_CHECKER") or shutil.which("logos")
    if not checker:
        pytest.skip("An installed Logos v2 checker is required")
    artifact = {
        "format": "logos-proof-v2",
        "foundation": "logos-foundation-v1",
        "declarations": declarations + [target],
        "target": target["id"],
    }
    result = subprocess.run(
        [checker, "check", "--strict", "--json", "-"],
        input=json.dumps(artifact, separators=(",", ":")),
        cwd=tmp_path, text=True, capture_output=True, timeout=10,
    )
    assert result.returncode == expected_exit, result.stderr
    if expected_exit:
        error = json.loads(result.stderr)
        assert error["protocol_version"] == 2
        assert error["status"] == "error"
        assert "type mismatch" in error["error"]
        return
    receipt = json.loads(result.stdout)
    assert receipt["protocol_version"] == 2
    assert receipt["status"] == "verified"
    assert receipt["target"] == target["id"]
    assert receipt["type"] == target["type"]
    assert receipt["assumptions"] == []


def _int_conversion(tmp_path, declarations, expression, expected, *, literal=_int_literal, expected_exit=0):
    variable = {"tag": "var", "index": 0}
    equality = _inductive(
        "Test.intEq", [("Test.refl", (_INT,), (variable, variable))],
        indices=(_INT, _INT),
    )
    value = literal(expected)
    _replay(
        tmp_path, declarations + [equality],
        _theorem(
            "Test.result", _app("Test.intEq", expression, value),
            _app("Test.refl", value),
        ),
        expected_exit=expected_exit,
    )


def _sequence_prelude(*roots):
    return _required_declarations(
        _integer_declarations() + _order_declarations() + _sequence_declarations(), roots,
    )


@pytest.mark.parametrize("index,expected", [(0, -2), (1, 3), (2, 0), (-1, 0)])
def test_sequence_read(tmp_path, index, expected):
    _int_conversion(
        tmp_path, _sequence_prelude("Seq.nth"),
        _app("Seq.nth", _seq_literal([-2, 3]), _compact_int(index)), expected, literal=_compact_int,
    )


def test_sequence_length(tmp_path):
    _int_conversion(
        tmp_path, _sequence_prelude("Seq.len"),
        _app("Seq.len", _seq_literal([-2, 3])), 2, literal=_compact_int,
    )


def test_integer_reflexivity_is_universal(tmp_path):
    from logos.foundation_v2.arithmetic import _lambda, _pi

    _replay(
        tmp_path, _sequence_prelude("le_refl"),
        _theorem(
            "Test.result", _pi(_INT, lambda a: _app("Int.le", a, a)),
            _lambda(_INT, lambda a: _app("le_refl", a)),
        ),
    )


# Exact stamp from the frozen complete-trace target.
_TRACE_STAMP = 107887098832191144707980840506797882036763697702787606072354650306523584149934


@pytest.mark.parametrize("n", [_TRACE_STAMP, -_TRACE_STAMP])
def test_compact_stamp_reflexivity(tmp_path, n):
    from logos.foundation_v2.arithmetic_compact import _compact_declarations, _int_literal

    assert abs(n).bit_length() == 256
    _int_conversion(
        tmp_path, _compact_declarations(), _int_literal(n), n, literal=_int_literal,
    )


@pytest.mark.parametrize("offset", [1, 1 << 249])
def test_compact_rejects_stamp_mutation(tmp_path, offset):
    from logos.foundation_v2.arithmetic_compact import _compact_declarations, _int_literal

    _int_conversion(
        tmp_path, _compact_declarations(), _int_literal(_TRACE_STAMP + offset), _TRACE_STAMP,
        literal=_int_literal, expected_exit=1,
    )


@pytest.mark.parametrize("n", [0, 1, -1, 8, -9, _TRACE_STAMP, -_TRACE_STAMP, (1 << 255) - 1])
@pytest.mark.parametrize("operation,calculate", [
    ("Int.succ", lambda n: n + 1),
    ("Int.pred", lambda n: n - 1),
    ("Int.neg", lambda n: -n),
])
def test_compact_signed_steps(tmp_path, n, operation, calculate):
    from logos.foundation_v2.arithmetic_compact import (
        _compact_declarations, _compact_step_declarations, _int_literal,
    )

    _int_conversion(
        tmp_path, _compact_declarations() + _compact_step_declarations(),
        _app(operation, _int_literal(n)), calculate(n), literal=_int_literal,
    )


@pytest.mark.parametrize("a,b", [
    (7, 1), (64, 17), (-36, 55), (53, -60), (-25, -63), (-100, 100),
    (_TRACE_STAMP, 1), (_TRACE_STAMP, -1), (-_TRACE_STAMP, 1),
])
@pytest.mark.parametrize("operation,calculate", [("Int.add", lambda a, b: a + b), ("Int.sub", lambda a, b: a - b)])
def test_compact_signed_arithmetic(tmp_path, operation, calculate, a, b):
    from logos.foundation_v2.arithmetic_compact import (
        _compact_add_declarations, _compact_declarations, _compact_step_declarations, _int_literal,
    )

    _int_conversion(
        tmp_path, _compact_declarations() + _compact_step_declarations() + _compact_add_declarations(),
        _app(operation, _int_literal(a), _int_literal(b)), calculate(a, b), literal=_int_literal,
    )


@pytest.mark.parametrize("a,b", [(0, -3), (7, 3), (-7, 3), (7, -3), (-7, -3), (6, -3), (-6, 3), (1, -3), (169, 7), (-101, 19)])
@pytest.mark.parametrize("operation,calculate", [("Int.mul", lambda a, b: a * b), ("Int.div", lambda a, b: a // b)])
def test_compact_product_and_quotient(tmp_path, operation, calculate, a, b):
    declarations = _required_declarations(_arithmetic_declarations(), [operation])
    _int_conversion(
        tmp_path, declarations, _app(operation, _int_literal(a), _int_literal(b)),
        calculate(a, b), literal=_int_literal,
    )



def test_sequence_length_is_nonnegative_for_every_sequence(tmp_path):
    from logos.foundation_v2.arithmetic import _lambda, _pi

    _replay(
        tmp_path, _sequence_prelude("length_nonneg"),
        _theorem(
            "Test.result",
            _pi(_SEQ, lambda xs: _app("Int.le", _compact_int(0), _app("Seq.len", xs))),
            _lambda(_SEQ, lambda xs: _app("length_nonneg", xs)),
        ),
    )


def test_sorted_elimination_for_arbitrary_integer_sequences(tmp_path):
    from logos.foundation_v2.arithmetic import _pi

    def bind(make, xs, i, j, answer):
        return make(_app("Seq.sorted", xs), lambda sorted_: make(
            _app("Int.le", _compact_int(0), i), lambda lo: make(
                _app("Int.le", i, j), lambda gap: make(
                    _app("Int.lt", j, _app("Seq.len", xs)), lambda hi: answer(sorted_, lo, gap, hi),
                ),
            ),
        ))

    def claim(xs, i, j):
        return bind(_pi, xs, i, j, lambda *_: _app(
            "Int.le", _app("Seq.nth", xs, i), _app("Seq.nth", xs, j),
        ))

    declarations = _sequence_prelude("sorted_elim")
    target = declarations[-1]
    expected_type = _pi(_SEQ, lambda xs: _pi(
        _INT, lambda i: _pi(_INT, lambda j: claim(xs, i, j)),
    ))
    assert target["type"] == expected_type
    _replay(tmp_path, declarations[:-1], target)


def _logic_fixture():
    """The common Prelude's wire contract, without importing a sibling branch."""
    from logos.foundation_v2.arithmetic import _app, _pi, _universe

    def var(index):
        return {"tag": "var", "index": index}

    def family(identifier, parameters, indices, constructors, eliminate=True):
        block = _inductive(identifier, constructors, indices=indices, eliminators=())
        block["parameters"] = parameters
        if eliminate:
            block["eliminators"] = [{"id": f"{identifier}.elim.0", "sort": 0}]
        return block

    return [
        family("logic.False", [], [], []),
        family(
            "logic.Or.0.0", [_universe()] * 2, [],
            [("logic.Or.0.0.left", (var(1),), ()), ("logic.Or.0.0.right", (var(0),), ())],
        ),
        family(
            "logic.And.0.0", [_universe()] * 2, [],
            [("logic.And.0.0.intro", (var(1), var(1)), ())],
            eliminate=False,
        ),
        family(
            "logic.Exists.0.0", [_universe(), _pi(var(0), lambda _: _universe())], [],
            [("logic.Exists.0.0.intro", (var(1), _app(var(1), var(0))), ())],
            eliminate=False,
        ),
        family(
            "logic.Eq.0", [_universe(), var(0)], [var(1)],
            [("logic.Eq.0.refl", (), (var(0),))],
        ),
    ]


@pytest.mark.parametrize("law", ["lt_to_le", "lt_dne", "lt_decidable", "lt_irrefl", "eq_symm", "add_zero", "mul_one"])
def test_universal_order_and_equality_laws(tmp_path, law):
    from logos.foundation_v2.arithmetic import _global, _pi
    from logos.foundation_v2.arithmetic_equality import _equality_declarations

    def claim(a, b):
        lt = _app("Int.lt", a, b)
        le = _app("Int.le", a, b)
        false = _global("logic.False")
        not_lt = _pi(lt, lambda _: false)
        if law == "lt_to_le":
            return _pi(lt, lambda _: le)
        if law == "lt_dne":
            return _pi(_pi(not_lt, lambda _: false), lambda _: lt)
        if law == "lt_decidable":
            return _app("logic.Or.0.0", lt, not_lt)
        return _pi(_app("logic.Eq.0", _INT, a, b), lambda _: _app("logic.Eq.0", _INT, b, a))

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _logic_order_declarations() + _equality_declarations(),
        [law],
    )
    target = declarations[-1]
    assert target["id"] == law
    expected_type = _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b)))
    if law == "lt_irrefl":
        expected_type = _pi(_INT, lambda a: _pi(_app("Int.lt", a, a), lambda _: _global("logic.False")))
    if law in {"add_zero", "mul_one"}:
        operation, value = ("Int.add", 0) if law == "add_zero" else ("Int.mul", 1)
        expected_type = _pi(_INT, lambda a: _app(
            "logic.Eq.0", _INT, _app(operation, a, _compact_int(value)), a,
        ))
    assert target["type"] == expected_type
    _replay(tmp_path, declarations[:-1], target)


def test_bounded_least_for_any_decidable_predicate_with_a_witness(tmp_path):
    from logos.foundation_v2.arithmetic import _NAT, _arithmetic_declarations, _global, _lambda, _pi, _universe
    from logos.foundation_v2.arithmetic_least import _bounded_least_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _bounded_least_declarations(),
        ["Nat.boundedLeast"],
    )
    target = declarations[-1]

    def neg(prop):
        return _pi(prop, lambda _: _global("logic.False"))

    def claim(p):
        decision = _pi(_NAT, lambda n: _app("logic.Or.0.0", _app(p, n), neg(_app(p, n))))
        witness = _lambda(_NAT, lambda n: _app(
            "logic.And.0.0", _app(p, n), _pi(
                _NAT, lambda m: _pi(_app("Nat.lt", m, n), lambda _: neg(_app(p, m))),
            ),
        ))
        return _pi(decision, lambda _: _pi(
            _NAT, lambda upper: _pi(_app(p, upper), lambda _: _app("logic.Exists.0.0", _NAT, witness)),
        ))

    assert target["id"] == "Nat.boundedLeast"
    assert target["type"] == _pi(_pi(_NAT, lambda _: _universe()), claim)
    _replay(tmp_path, declarations[:-1], target)


@pytest.mark.parametrize("lo,hi,expected", [(0, 4, -7), (1, 3, 8), (2, 4, 12), (3, 3, 0)])
def test_sequence_slice_first(tmp_path, lo, hi, expected):
    xs = _seq_literal([-7, 8, 12, 3])
    slice_ = _app("Seq.slice", xs, _compact_int(lo), _compact_int(hi))
    _int_conversion(
        tmp_path, _sequence_prelude("Seq.nth", "Seq.slice"),
        _app("Seq.nth", slice_, _compact_int(0)), expected, literal=_compact_int,
    )


def test_exact_stamp_arithmetic_and_order_share_one_checked_environment(tmp_path):
    from logos.foundation_v2.arithmetic import _global

    stamp = _compact_int(_TRACE_STAMP)
    quotient = _compact_int(-3)
    division = _app("Int.div", _compact_int(-7), _compact_int(3))
    equal = "logic.Eq.0"
    and_ = "logic.And.0.0"
    stamp_type = _app(equal, _INT, stamp, stamp)
    division_type = _app(equal, _INT, division, quotient)
    order_type = _app("Int.lt", quotient, _compact_int(2))
    laws_type = _app(and_, division_type, order_type)
    target_type = _app(and_, stamp_type, laws_type)
    proof = _app(
        f"{and_}.intro", stamp_type, laws_type, _app(f"{equal}.refl", _INT, stamp),
        _app(f"{and_}.intro", division_type, order_type,
             _app(f"{equal}.refl", _INT, quotient), _global("Order.tt")),
    )
    prelude = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations(),
        ["logic.And.0.0.intro", "logic.Eq.0.refl", "Int.div", "Int.lt"],
    )
    assert [d["id"] for d in prelude].count("Int") == 1
    _replay(tmp_path, prelude, _theorem("Test.mixed", target_type, proof))
    changed_stamp = _app(equal, _INT, stamp, _compact_int(_TRACE_STAMP + 1))
    _replay(
        tmp_path, prelude, _theorem("Test.mixed", _app(and_, changed_stamp, laws_type), proof),
        expected_exit=1,
    )


@pytest.mark.parametrize("law", ["seq_empty_len", "seq_singleton_len", "seq_singleton_at"])
def test_sequence_constructor_laws(tmp_path, law):
    from logos.foundation_v2.arithmetic import _global, _pi
    from logos.foundation_v2.sequence import _sequence_equality_declarations

    prelude = _logic_fixture() + _integer_declarations() + _sequence_declarations()
    declarations = _required_declarations(prelude + _sequence_equality_declarations(), [law])
    target = declarations[-1]

    def eq(a, b):
        return _app("logic.Eq.0", _INT, a, b)

    if law == "seq_empty_len":
        expected = eq(_app("Seq.len", _global("Seq.nil")), _compact_int(0))
    elif law == "seq_singleton_len":
        expected = _pi(_INT, lambda n: eq(_app("Seq.len", _app("Seq.singleton", n)), _compact_int(1)))
    else:
        expected = _pi(_INT, lambda n: eq(_app("Seq.nth", _app("Seq.singleton", n), _compact_int(0)), n))
    assert target["id"] == law
    assert target["type"] == expected
    _replay(tmp_path, declarations[:-1], target)


def test_compact_magnitude_successor_induction(tmp_path):
    from logos.foundation_v2.arithmetic import _arithmetic_declarations, _arrow, _pi, _universe
    from logos.foundation_v2.arithmetic_compact import _MAGNITUDE, _magnitude_literal
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _magnitude_induction_declarations(),
        ["Magnitude.induction"],
    )
    target = declarations[-1]
    expected = _pi(_arrow(_MAGNITUDE, _universe()), lambda p: _arrow(
        _app(p, _magnitude_literal(0)), _arrow(
            _pi(_MAGNITUDE, lambda m: _arrow(_app(p, m), _app(p, _app("Magnitude.succ", m)))),
            _pi(_MAGNITUDE, lambda m: _app(p, m)),
        ),
    ))
    assert target["id"] == "Magnitude.induction"
    assert target["type"] == expected
    _replay(tmp_path, declarations[:-1], target)


def test_signed_zero_bound_induction_matches_legacy_shape(tmp_path):
    from logos.foundation_v2.arithmetic import _arithmetic_declarations, _arrow, _pi, _universe
    from logos.foundation_v2.arithmetic_induction import _signed_induction_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _signed_induction_declarations(),
        ["Int.inductFromZero"],
    )
    target = declarations[-1]
    zero = _compact_int(0)
    one = _compact_int(1)

    def nonneg(i):
        return _app("Int.le", zero, i)

    def claim(p):
        step = _pi(_INT, lambda i: _arrow(
            nonneg(i), _arrow(_app(p, i), _app(p, _app("Int.add", i, one))),
        ))
        return _arrow(_app(p, zero), _arrow(
            step, _pi(_INT, lambda i: _arrow(nonneg(i), _app(p, i))),
        ))

    assert target["id"] == "Int.inductFromZero"
    assert target["type"] == _pi(_arrow(_INT, _universe()), claim)
    _replay(tmp_path, declarations[:-1], target)


@pytest.mark.parametrize("law", ["not_lt_zero_le", "zero_le_not_lt", "zero_le_add_one"])
def test_neutral_zero_bound_laws(tmp_path, law):
    from logos.foundation_v2.arithmetic import _arrow, _global, _pi
    from logos.foundation_v2.arithmetic_order_dual import _zero_order_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations() + _zero_order_declarations(),
        [law],
    )
    target = declarations[-1]
    zero = _compact_int(0)

    def claim(a):
        not_lt = _arrow(_app("Int.lt", a, zero), _global("logic.False"))
        nonnegative = _app("Int.le", zero, a)
        if law == "not_lt_zero_le":
            return _arrow(not_lt, nonnegative)
        if law == "zero_le_not_lt":
            return _arrow(nonnegative, not_lt)
        return _arrow(nonnegative, _app("Int.le", zero, _app("Int.add", a, _compact_int(1))))

    assert target["id"] == law
    assert target["type"] == _pi(_INT, claim)
    _replay(tmp_path, declarations[:-1], target)


def test_open_addition_congruence_from_frozen_row_30(tmp_path):
    from logos.foundation_v2.arithmetic import _arrow, _lambda, _pi
    from logos.foundation_v2.arithmetic_induction import _eq, _refl, _transport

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

    declarations = _required_declarations(_logic_fixture() + _arithmetic_declarations() + [generic], ["Test.genericCongruence", "Int.add"])
    target = _theorem("Test.openAddCongruence", variables(_pi, claim), variables(_lambda, proof))
    _replay(tmp_path, declarations, target)


def test_factored_positive_fold_matches_direct_structural_recursion(tmp_path):
    from logos.foundation_v2.arithmetic import _arrow, _pi, _universe
    from logos.foundation_v2.arithmetic_compact import _DIGIT, _POSITIVE, _digit, _positive_induct
    from logos.foundation_v2.arithmetic_fold import _fold_equivalence_declarations

    def expected(result):
        terminal_type = _arrow(_DIGIT, result)
        step_type = _arrow(_DIGIT, _arrow(_POSITIVE, _arrow(result, result)))

        def law(terminal, step, p):
            direct = _positive_induct(
                lambda _: result,
                [_app(terminal, _digit(k)) for k in range(1, 8)],
                lambda low, high, tail: _app(step, low, high, tail),
                p,
            )
            return _app("logic.Eq.0", result, _app("Positive.fold", result, p, terminal, step), direct)

        return _pi(terminal_type, lambda terminal: _pi(
            step_type, lambda step: _pi(_POSITIVE, lambda p: law(terminal, step, p)),
        ))

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _fold_equivalence_declarations(),
        ["Positive.foldAgrees"],
    )
    target = declarations[-1]
    assert target["type"] == _pi(_universe(), expected)
    _replay(tmp_path, declarations[:-1], target)


@pytest.mark.parametrize("a,b", [
    (63, 1), (511, 2), (4096, 7), (-65, 57),
    (83, -113), (-513, -7), (-800, 9), (720, -8),
])
@pytest.mark.parametrize("operation,compute", [
    ("Int.add", lambda a, b: a + b), ("Int.sub", lambda a, b: a - b),
    ("Int.mul", lambda a, b: a * b), ("Int.div", lambda a, b: a // b),
])
def test_factored_signed_operations_match_python(tmp_path, a, b, operation, compute):
    declarations = _required_declarations(_arithmetic_declarations(), [operation])
    _int_conversion(
        tmp_path, declarations, _app(operation, _compact_int(a), _compact_int(b)),
        compute(a, b), literal=_compact_int,
    )


@pytest.mark.parametrize("outer,inner", [("pred", "succ"), ("succ", "pred")])
def test_signed_steps_are_inverse(tmp_path, outer, inner):
    from logos.foundation_v2.arithmetic import _pi
    from logos.foundation_v2.arithmetic_induction import _eq
    from logos.foundation_v2.arithmetic_step import _step_declarations

    identifier = f"Int.{outer}{inner.capitalize()}"
    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _step_declarations(), [identifier],
    )
    assert declarations[-1]["type"] == _pi(_INT, lambda n: _eq(
        _INT, _app(f"Int.{outer}", _app(f"Int.{inner}", n)), n,
    ))
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_compact_difference_self(tmp_path):
    from logos.foundation_v2.arithmetic import _pi
    from logos.foundation_v2.arithmetic_compact import _MAGNITUDE
    from logos.foundation_v2.arithmetic_difference import _difference_declarations
    from logos.foundation_v2.arithmetic_equality import _equality_declarations
    from logos.foundation_v2.arithmetic_induction import _eq

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _equality_declarations()
        + _difference_declarations(), ["Int.differenceSelf"],
    )
    assert declarations[-1]["type"] == _pi(_MAGNITUDE, lambda m: _eq(
        _INT, _app("Int.difference", m, m), _int_literal(0),
    ))
    # These compact data families need only elimination into small types here.
    for declaration in declarations:
        if declaration["id"] in {"Digit", "Positive", "Magnitude", "Int"}:
            declaration["eliminators"] = [
                eliminator for eliminator in declaration["eliminators"] if eliminator["sort"] == 0
            ]
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_positive_comparison_agrees_with_direct_digit_recursion(tmp_path):
    from logos.foundation_v2.arithmetic_fold import (
        _fold_equivalence_declarations, _positive_comparison_equivalence,
    )

    target = _positive_comparison_equivalence()
    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _fold_equivalence_declarations() + [target], [target["id"]],
    )
    _replay(tmp_path, declarations[:-1], target)


@pytest.mark.parametrize("identifier", ["Seq.lenCons", "Seq.nthConsSucc", "Seq.takeConsSucc", "Seq.dropConsSucc"])
def test_sequence_cons_equations(tmp_path, identifier):
    from logos.foundation_v2.arithmetic_step import _step_declarations
    from logos.foundation_v2.sequence import _sequence_step_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _step_declarations()
        + _order_declarations() + _sequence_declarations() + _sequence_step_declarations(),
        [identifier],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("identifier", ["Seq.concatNthBoundary", "Seq.concatTakePrefix", "Seq.concatDropPrefix", "Seq.concatSlicePrefix"])
def test_sequence_concat_boundary(tmp_path, identifier):
    from logos.foundation_v2.arithmetic_step import _step_declarations
    from logos.foundation_v2.sequence import _sequence_concat_boundary_declarations, _sequence_step_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _step_declarations()
        + _order_declarations() + _sequence_declarations() + _sequence_step_declarations()
        + _sequence_concat_boundary_declarations(), [identifier],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_compact_comparator_returns_equal_on_signed_diagonal(tmp_path):
    from logos.foundation_v2.arithmetic import _pi
    from logos.foundation_v2.arithmetic_induction import _eq
    from logos.foundation_v2.arithmetic_order import _CMP, _EQ
    from logos.foundation_v2.arithmetic_order_soundness import _comparison_equations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _comparison_equations(), ["Int.compareSelf"],
    )
    assert declarations[-1]["type"] == _pi(_INT, lambda a: _eq(_CMP, _EQ, _app("Int.compare", a, a)))
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("digit", range(8))
def test_compact_low_addition_tracks_successor(tmp_path, digit):
    from logos.foundation_v2.arithmetic_addition import _addition_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _addition_declarations(), [f"Magnitude.addLowSucc{digit}"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_compact_addition_agrees_with_successor_at_one(tmp_path):
    from logos.foundation_v2.arithmetic_addition import _addition_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _addition_declarations(),
        ["Positive.addOneLeft"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("identifier", ["Int.classifyAddendView", "Int.addGeneralOneLeft"])
def test_signed_addend_view_and_one_left(tmp_path, identifier):
    from logos.foundation_v2.arithmetic_addition import _addition_declarations
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_ring_laws_add import _add_comm_declarations
    from logos.foundation_v2.arithmetic_ring_laws_add_view import _view_declarations
    from logos.foundation_v2.arithmetic_step import _step_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _addition_declarations()
        + _magnitude_induction_declarations() + _step_declarations()
        + _add_comm_declarations() + _view_declarations(), [identifier],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_computational_strict_inequality(tmp_path):
    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _logic_order_declarations(), ["lt_neq"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_natural_equality_is_constructively_decidable(tmp_path):
    from logos.foundation_v2.arithmetic import _NAT, _arrow, _pi
    from logos.foundation_v2.arithmetic_induction import _eq
    from logos.foundation_v2.arithmetic_least import _natural_equality_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _natural_equality_declarations(), ["Nat.eqDecidable"],
    )

    def decision(a, b):
        same = _eq(_NAT, a, b)
        return _app("logic.Or.0.0", same, _arrow(same, _app("logic.False")))

    assert declarations[-1]["type"] == _pi(_NAT, lambda a: _pi(_NAT, lambda b: decision(a, b)))
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_natural_bounded_divisibility_is_constructively_decidable(tmp_path):
    from logos.foundation_v2.arithmetic_least import _bounded_divisibility_declarations, _bounded_least_declarations

    logic = _logic_fixture()
    for declaration in logic:
        if declaration["id"] in {"logic.Exists.0.0", "logic.And.0.0"}:
            declaration["eliminators"] = [{"id": f"{declaration['id']}.elim.0", "sort": 0}]

    declarations = _required_declarations(
        logic + _arithmetic_declarations() + _order_declarations()
        + _bounded_least_declarations() + _bounded_divisibility_declarations(), ["Nat.dividesWithQuotientBelow"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_sequence_concat_length_at_right_singleton(tmp_path):
    from logos.foundation_v2.sequence import _sequence_singleton_concat_length_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations()
        + _sequence_declarations() + _sequence_singleton_concat_length_declarations(),
        ["Seq.concatLengthRightSingleton"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


@pytest.mark.parametrize("root", ["Magnitude.succInjective", "Magnitude.zeroNotSucc"])
def test_compact_natural_successor_is_injective_and_disjoint(tmp_path, root):
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_step import _magnitude_step_injectivity_declarations, _step_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _magnitude_induction_declarations() + _step_declarations()
        + _magnitude_step_injectivity_declarations(), [root],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_compact_numerals_reflect_natural_equality(tmp_path):
    from logos.foundation_v2.arithmetic_induction import _compact_numerals_injective, _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_step import _magnitude_step_injectivity_declarations, _step_declarations

    target = _compact_numerals_injective()
    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _magnitude_induction_declarations() + _step_declarations()
        + _magnitude_step_injectivity_declarations() + [target], [target["id"]],
    )
    _replay(tmp_path, declarations[:-1], target)


def test_every_compact_integer_has_a_signed_natural_numeral(tmp_path):
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_numeral import _signed_numeral_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _magnitude_induction_declarations()
        + _signed_numeral_declarations(),
        ["SignedNumeral.toIntSurjective"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_the_signed_natural_numeral_representation_is_unique(tmp_path):
    from logos.foundation_v2.arithmetic_induction import _compact_numerals_injective, _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_numeral import _signed_numeral_declarations
    from logos.foundation_v2.arithmetic_step import _magnitude_step_injectivity_declarations, _step_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _magnitude_induction_declarations() + _step_declarations() + _magnitude_step_injectivity_declarations()
        + [_compact_numerals_injective()] + _signed_numeral_declarations(), ["SignedNumeral.toIntInjective"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_structural_signed_numerals_order_both_signs(tmp_path):
    from logos.foundation_v2.arithmetic import _nat_literal
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_least import _bounded_least_declarations
    from logos.foundation_v2.arithmetic_numeral import (
        _negative, _nonnegative, _signed_lt, _signed_numeral_declarations, _signed_numeral_order_declarations,
    )

    cases = [
        (_negative(_nat_literal(4)), _negative(_nat_literal(2))),
        (_negative(_nat_literal(3)), _nonnegative(_nat_literal(0))),
        (_nonnegative(_nat_literal(2)), _nonnegative(_nat_literal(3))),
    ]
    registry = (
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _magnitude_induction_declarations() + _bounded_least_declarations()
        + _signed_numeral_declarations() + _signed_numeral_order_declarations()
    )
    declarations = _required_declarations(registry, ["SignedNumeral.lt", "Order.tt"])
    for a, b in cases:
        _replay(tmp_path, declarations, _theorem("Test.numeralLt", _signed_lt(a, b), _app("Order.tt")))
        _replay(
            tmp_path, declarations, _theorem("Test.numeralLt", _signed_lt(b, a), _app("Order.tt")), expected_exit=1,
        )


def test_zero_is_a_left_identity_on_nonnegative_compact_integers(tmp_path):
    from logos.foundation_v2.arithmetic_addition import _addition_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _addition_declarations(), ["Int.addZeroLeftNonnegative"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_factored_signed_addition_agrees_with_original_sign_recursion(tmp_path):
    from logos.foundation_v2.arithmetic_fold import _signed_addition_equivalence

    target = _signed_addition_equivalence()
    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + [target], [target["id"]],
    )
    _replay(tmp_path, declarations[:-1], target)


def test_compact_nonnegative_left_one_uses_the_exact_signed_operator(tmp_path):
    from logos.foundation_v2.arithmetic_addition import _addition_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _addition_declarations(), ["Int.addOneNonnegative"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_positive_addition_has_right_zero(tmp_path):
    from logos.foundation_v2.arithmetic_addition import _addition_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _addition_declarations(), ["Positive.addZeroRight"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_structural_signed_numeral_trichotomy(tmp_path):
    from logos.foundation_v2.arithmetic_least import _bounded_least_declarations
    from logos.foundation_v2.arithmetic_numeral import _signed_numeral_declarations, _signed_numeral_order_declarations
    from logos.foundation_v2.arithmetic_numeral_order import _signed_numeral_linear_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _bounded_least_declarations() + _signed_numeral_declarations() + _signed_numeral_order_declarations()
        + _signed_numeral_linear_declarations(), ["SignedNumeral.trichotomy"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_compact_signed_integer_equality_is_constructively_decidable(tmp_path):
    from logos.foundation_v2.arithmetic_induction import _compact_numerals_injective, _magnitude_induction_declarations
    from logos.foundation_v2.arithmetic_least import _natural_equality_declarations
    from logos.foundation_v2.arithmetic_numeral import _signed_numeral_declarations
    from logos.foundation_v2.arithmetic_numeral_equality import _compact_equality_decision_declarations
    from logos.foundation_v2.arithmetic_step import _magnitude_step_injectivity_declarations, _step_declarations

    logic = _logic_fixture()
    for declaration in logic:
        if declaration["id"] == "logic.Exists.0.0":
            declaration["eliminators"] = [{"id": "logic.Exists.0.0.elim.0", "sort": 0}]
    declarations = _required_declarations(
        logic + _arithmetic_declarations() + _order_declarations() + _natural_equality_declarations()
        + _magnitude_induction_declarations() + _step_declarations() + _magnitude_step_injectivity_declarations()
        + [_compact_numerals_injective()] + _signed_numeral_declarations() + _compact_equality_decision_declarations(),
        ["Int.eqDecidable"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_finite_quotient_cover_decides_the_original_signed_existential(tmp_path):
    from logos.foundation_v2.arithmetic_divisibility import _finite_cover_divisibility_declarations
    from logos.foundation_v2.arithmetic_least import _bounded_divisibility_declarations, _bounded_least_declarations

    logic = _logic_fixture()
    for declaration in logic:
        if declaration["id"] in {"logic.Exists.0.0", "logic.And.0.0"}:
            declaration["eliminators"] = [{"id": f"{declaration['id']}.elim.0", "sort": 0}]
    declarations = _required_declarations(
        logic + _arithmetic_declarations() + _order_declarations()
        + _bounded_least_declarations() + _bounded_divisibility_declarations()
        + _finite_cover_divisibility_declarations(), ["Int.existsDecidableWithFiniteCover"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_positive_dividend_excludes_negative_quotient(tmp_path):
    from logos.foundation_v2.arithmetic_divisibility import _positive_quotient_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _positive_quotient_declarations(), ["Int.noNegativeQuotientOfPositive"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_excluding_negative_witnesses_gives_an_exact_natural_numeral(tmp_path):
    from logos.foundation_v2.arithmetic_divisibility import _positive_quotient_declarations
    from logos.foundation_v2.arithmetic_induction import _magnitude_induction_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _magnitude_induction_declarations() + _positive_quotient_declarations(),
        ["Int.naturalNumeralWhenNegativesExcluded"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])


def test_above_one_implies_exact_positive_compact_representation(tmp_path):
    from logos.foundation_v2.arithmetic_divisibility import _positive_quotient_declarations

    declarations = _required_declarations(
        _logic_fixture() + _arithmetic_declarations() + _order_declarations()
        + _positive_quotient_declarations(), ["Int.aboveOneHasPositiveMagnitude"],
    )
    _replay(tmp_path, declarations[:-1], declarations[-1])
