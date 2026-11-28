"""Experimental indexed order evidence over compact signed integers.

A strict comparison consists of one or more exact signed successor steps.
The production arithmetic_order declarations cannot share a registry with
this module because both providers declare Int.lt and Int.le.
"""

from .arithmetic import (
    _INT, _NAT, _ZERO, _app, _arrow, _inductive, _lambda, _pi, _succ, _theorem,
)
from .arithmetic_compact import _curried_definition, _int_literal
from .arithmetic_induction import _eq, _refl, _transport
from .arithmetic_least import _nat_induct


def _var(index):
    return {"tag": "var", "index": index}


def _lt(a, b):
    return _app("Int.lt", a, b)


def _le(a, b):
    return _app("Int.le", a, b)


def _next(a):
    return _app("Int.succ", a)


def _advance(steps, a):
    return _app("Int.advance", steps, a)


def _successor_repeat(n, a):
    result = _arrow(_INT, _INT)
    return _app(
        _nat_induct(
            lambda _: result, _lambda(_INT, lambda x: x),
            lambda _, ih: _lambda(_INT, lambda x: _app(ih, _next(x))), n,
        ), a,
    )


def _relation_declarations():
    return [
        _inductive("Int.lt", [
            ("Int.lt.next", (_INT,), (_var(0), _next(_var(0)))),
            ("Int.lt.prepend", (_INT, _INT, _lt(_next(_var(1)), _var(0))), (_var(2), _var(1))),
        ], indices=(_INT, _INT), eliminators=(0, 1)),
        _inductive("Int.le", [
            ("Int.le.refl", (_INT,), (_var(0), _var(0))),
            ("Int.le.strict", (_INT, _INT, _lt(_var(1), _var(0))), (_var(2), _var(1))),
        ], indices=(_INT, _INT), eliminators=(0, 1)),
    ]


def _predecessor_lt():
    def claim(a, b):
        return _arrow(_lt(_app("Int.add", a, _int_literal(1)), b), _lt(a, b))

    return _theorem(
        "path_predecessor_lt",
        _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _app("Int.lt.prepend", a, b))),
    )


def _gap_body(a, b, n):
    return _eq(_INT, _advance(_succ(n), a), b)


def _gap(a, b):
    return _app("logic.Exists.0.0", _NAT, _lambda(_NAT, lambda n: _gap_body(a, b, n)))


def _witness_gap(a, b, n, path):
    return _app(
        "logic.Exists.0.0.intro", _NAT, _lambda(_NAT, lambda k: _gap_body(a, b, k)), n, path,
    )


def _shift_gap(a, b, witness):
    body = _lambda(_NAT, lambda n: _gap_body(_next(a), b, n))
    return _app(
        "logic.Exists.0.0.elim.0", _NAT, body,
        _lambda(_gap(_next(a), b), lambda _: _gap(a, b)),
        _lambda(_NAT, lambda n: _lambda(_gap_body(_next(a), b, n), lambda path: _witness_gap(
            a, b, _succ(n), path,
        ))),
        witness,
    )


def _gap_soundness():
    def claim(a, b):
        return _arrow(_lt(a, b), _gap(a, b))

    def proof(a, b):
        return _lambda(_lt(a, b), lambda p: _app(
            "Int.lt.rec0",
            _lambda(_INT, lambda lower: _lambda(_INT, lambda upper: _lambda(
                _lt(lower, upper), lambda _: _gap(lower, upper),
            ))),
            _lambda(_INT, lambda lo: _witness_gap(lo, _next(lo), _ZERO, _refl(_INT, _next(lo)))),
            _lambda(_INT, lambda lo: _lambda(_INT, lambda hi: _lambda(
                _lt(_next(lo), hi), lambda _: _lambda(
                    _gap(_next(lo), hi), lambda witness: _app("Int.lt.shiftGap", lo, hi, witness),
                ),
            ))),
            a, b, p,
        ))

    return _theorem(
        "Int.lt.toGap",
        _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: proof(a, b))),
    )


def _advance_lt():
    def motive(n):
        return _pi(_INT, lambda a: _lt(a, _advance(_succ(n), a)))

    def step(n, ih):
        return _lambda(_INT, lambda a: _app(
            "Int.lt.prepend", a, _advance(_succ(n), _next(a)), _app(ih, _next(a)),
        ))

    return _theorem(
        "Int.lt.advance", _pi(_NAT, motive),
        _lambda(_NAT, lambda n: _nat_induct(
            motive, _lambda(_INT, lambda a: _app("Int.lt.next", a)), step, n,
        )),
    )


def _gap_completeness():
    def claim(a, b):
        return _arrow(_gap(a, b), _lt(a, b))

    def proof(a, b):
        return _lambda(_gap(a, b), lambda witness: _app(
            "logic.Exists.0.0.elim.0", _NAT, _lambda(_NAT, lambda n: _gap_body(a, b, n)),
            _lambda(_gap(a, b), lambda _: _lt(a, b)),
            _lambda(_NAT, lambda n: _lambda(_gap_body(a, b, n), lambda gap: _transport(
                _INT, _advance(_succ(n), a), b, gap,
                lambda x: _lt(a, x), _app("Int.lt.advance", n, a),
            ))),
            witness,
        ))

    return _theorem(
        "Int.lt.fromGap",
        _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: proof(a, b))),
    )


def _nominal_order_declarations():
    """Provide strict/non-strict indexed order and its checked gap characterization."""
    return [
        *_relation_declarations(),
        _predecessor_lt(),
        _curried_definition("Int.advance", (_NAT, _INT), _INT, _successor_repeat),
        _theorem(
            "Int.lt.shiftGap",
            _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_gap(_next(a), b), _gap(a, b)))),
            _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
                _gap(_next(a), b), lambda witness: _shift_gap(a, b, witness),
            ))),
        ),
        _gap_soundness(),
        _advance_lt(),
        _gap_completeness(),
        *_le_evidence(),
    ]


def _nonnegative(a):
    return _app("Int.nonnegative", a)


def _nonneg_intro(m):
    return _app("Int.nonnegative.intro", m)


def _nonnegative_step():
    from .arithmetic_compact import _MAGNITUDE

    def claim(x):
        return _nonnegative(_next(x))

    return _theorem(
        "Int.nonnegativeStep", _pi(_INT, lambda x: _arrow(_nonnegative(x), claim(x))),
        _lambda(_INT, lambda x: _lambda(_nonnegative(x), lambda witness: _app(
            "Int.nonnegative.rec0",
            _lambda(_INT, lambda y: _lambda(_nonnegative(y), lambda _: claim(y))),
            _lambda(_MAGNITUDE, lambda n: _nonneg_intro(_app("Magnitude.succ", n))),
            x, witness,
        ))),
    )


def _lt_preserves_nonnegative():
    def claim(a, b):
        return _arrow(_nonnegative(a), _nonnegative(b))

    return _theorem(
        "Int.lt.preservesNonnegative",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_lt(a, b), claim(a, b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(_lt(a, b), lambda proof: _app(
            "Int.lt.rec0",
            _lambda(_INT, lambda lo: _lambda(_INT, lambda hi: _lambda(
                _lt(lo, hi), lambda _: claim(lo, hi),
            ))),
            _lambda(_INT, lambda lo: _app("Int.nonnegativeStep", lo)),
            _lambda(_INT, lambda lo: _lambda(_INT, lambda hi: _lambda(
                _lt(_next(lo), hi), lambda _: _lambda(claim(_next(lo), hi), lambda ih: _lambda(
                    _nonnegative(lo), lambda at_lo: _app(ih, _app("Int.nonnegativeStep", lo, at_lo)),
                )),
            ))),
            a, b, proof,
        )))),
    )


def _nominal_nonnegative_declarations():
    from .arithmetic_compact import _MAGNITUDE

    return [
        _inductive("Int.nonnegative", [
            ("Int.nonnegative.intro", (_MAGNITUDE,), (_app("Int.nonneg", _var(0)),)),
        ], indices=(_INT,)),
        _nonnegative_step(),
        _lt_preserves_nonnegative(),
    ]


def _le_evidence():
    def statement(a, b):
        return _app("logic.Or.0.0", _eq(_INT, a, b), _lt(a, b))

    def unfold(a, b, evidence):
        return _app(
            "Int.le.rec0", _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
                _le(x, y), lambda _: statement(x, y),
            ))),
            _lambda(_INT, lambda x: _app(
                "logic.Or.0.0.left", _eq(_INT, x, x), _lt(x, x), _refl(_INT, x),
            )),
            _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
                _lt(x, y), lambda strict: _app("logic.Or.0.0.right", _eq(_INT, x, y), _lt(x, y), strict),
            ))),
            a, b, evidence,
        )

    def fold(a, b, evidence):
        equal, strict = _eq(_INT, a, b), _lt(a, b)
        return _app(
            "logic.Or.0.0.elim.0", equal, strict,
            _lambda(statement(a, b), lambda _: _le(a, b)),
            _lambda(equal, lambda path: _transport(
                _INT, a, b, path, lambda x: _le(a, x), _app("Int.le.refl", a),
            )),
            _lambda(strict, lambda p: _app("Int.le.strict", a, b, p)), evidence,
        )

    def direction(name, premise, conclusion, method):
        return _theorem(
            name, _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(premise(a, b), conclusion(a, b)))),
            _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
                premise(a, b), lambda p: method(a, b, p),
            ))),
        )

    return [
        direction("Int.le.toCases", _le, statement, unfold),
        direction("Int.le.fromCases", statement, _le, fold),
    ]
