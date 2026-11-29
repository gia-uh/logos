"""Indexed addend classification and the direct one-left signed addition law.

The legacy ``add_comm`` proof routes the one-addition boundary through
``Int.addGeneralOneRight`` and a second ``Int.classifyAddend`` traversal.  This
module keeps the alternative building blocks that were checked while looking
for a cheaper composition:

* ``Int.addendView`` indexes the actual integer together with its dispatch case,
  so eliminating the view refines the value as well as the case.  Constructors
  sit at the actual zero and one and at an arbitrary ``other i``.
* ``Int.classifyAddendView`` is the canonical witness for every signed integer;
  it reuses the existing nonnegative view under the signed dispatch.
* ``Int.addGeneralOneLeft`` proves ``Int.addGeneral 1 a = Int.succ a`` directly,
  with no second classification and no commutativity detour.

The composed ``add_comm`` over these blocks still exceeds the frozen
250,000-tick checker budget at ``Int.predOneDifference``; the two lemmas below
verify on their own in normal and strict mode with no assumptions.
"""

from .arithmetic import _INT, _app, _inductive, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _ADD_GENERAL, _ADD_KIND, _ADD_ONE, _ADD_ZERO, _MAGNITUDE, _int_literal,
    _positive_literal,
)
from .arithmetic_induction import _eq, _refl, _transport


_ZERO = _int_literal(0)
_ONE = _int_literal(1)


def _general_view(value, case):
    return _app("Int.addendView", value, case)


def _nonnegative_view(magnitude, case):
    return _app("Int.nonnegativeAddendView", magnitude, case)


def _addend_view_declarations():
    """Indexed classification view carrying the actual integer value."""
    return _inductive("Int.addendView", [
        ("Int.addendView.zero", (), (_ZERO, _ADD_ZERO)),
        ("Int.addendView.one", (), (_ONE, _ADD_ONE)),
        ("Int.addendView.other", (_INT,), ({"tag": "var", "index": 0}, _ADD_GENERAL)),
    ], indices=(_INT, _ADD_KIND))


def _classify_addend_view():
    """``Int.addendView i (Int.classifyAddend i)`` for every signed integer."""
    classify = _app("Int.classifyAddend")

    def claim(i):
        return _general_view(i, _app(classify, i))

    def nonnegative(m):
        return _app(
            "Int.nonnegativeAddendView.rec0",
            _lambda(_MAGNITUDE, lambda n: _lambda(_ADD_KIND, lambda c: _lambda(
                _nonnegative_view(n, c), lambda _: _general_view(_app("Int.nonneg", n), c),
            ))),
            _app("Int.addendView.zero"), _app("Int.addendView.one"),
            _lambda(_MAGNITUDE, lambda n: _app(
                "Int.addendView.other", _app("Int.nonneg", n),
            )),
            m, _app("Int.classifyAddend", _app("Int.nonneg", m)),
            _app("Int.classifyNonnegativeAddend", m),
        )

    def negative(m):
        return _app("Int.addendView.other", _app("Int.negSucc", m))

    return _theorem(
        "Int.classifyAddendView", _pi(_INT, claim),
        _lambda(_INT, lambda i: _app(
            "Int.rec0", _lambda(_INT, claim),
            _lambda(_MAGNITUDE, nonnegative), _lambda(_MAGNITUDE, negative), i,
        )),
    )


def _add_general_one_left():
    """``Int.addGeneral 1 a = Int.succ a`` without a commutativity detour."""
    add = _app("Int.addGeneral")
    one = _ONE

    def claim(a):
        return _eq(_INT, _app(add, one, a), _app("Int.succ", a))

    def nonnegative(m):
        written = _app("Positive.add", _positive_literal(1), m)
        before = _app("Int.nonneg", written)
        path = _app(
            "Magnitude.eqSymm", _app("Magnitude.succ", m), written,
            _app("Positive.addOneLeft", m),
        )
        return _transport(
            _MAGNITUDE, written, _app("Magnitude.succ", m), path,
            lambda n: _eq(_INT, before, _app("Int.nonneg", n)),
            _refl(_INT, before),
        )

    def negative(m):
        return _app("Int.predOneDifference", m)

    return _theorem(
        "Int.addGeneralOneLeft", _pi(_INT, claim),
        _lambda(_INT, lambda a: _app(
            "Int.rec0", _lambda(_INT, claim),
            _lambda(_MAGNITUDE, nonnegative), _lambda(_MAGNITUDE, negative), a,
        )),
    )


def _view_declarations():
    """The two checked lemmas and the indexed family they share."""
    return [_addend_view_declarations(), _classify_addend_view(), _add_general_one_left()]
