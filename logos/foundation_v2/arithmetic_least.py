"""Bounded least for predicates supplied with a constructive decision proof."""

from .arithmetic import (
    _NAT, _ZERO, _app, _arrow, _global, _lambda, _nat_cases, _pi, _succ,
    _theorem, _universe,
)
from .arithmetic_compact import _curried_definition
from .arithmetic_order import _EMPTY, _FALSE, _OR, _TT, _UNIT, _absurd, _not, _or

_U0 = _universe()
_PREDICATE = _arrow(_NAT, _U0)
_EQ = "logic.Eq.0"
_EXISTS = "logic.Exists.0.0"
_AND = "logic.And.0.0"


def _nat_induct(motive, zero, step, n, *, sort=0):
    return _app(
        f"Nat.rec{sort}", _lambda(_NAT, motive), zero,
        _lambda(_NAT, lambda k: _lambda(motive(k), lambda ih: step(k, ih))), n,
    )


def _below(a, b):
    return _app("Nat.lt", a, b)


def _nat_order(a, b):
    comparisons = _arrow(_NAT, _U0)
    return _app(_nat_induct(
        lambda _: comparisons, _lambda(_NAT, lambda _: _EMPTY),
        lambda _, previous: _lambda(
            _NAT, lambda m: _nat_cases(_U0, _UNIT, lambda k: _app(previous, k), m, sort=1),
        ), b, sort=1,
    ), a)


def _nat_eq(a, b):
    return _app(_EQ, _NAT, a, b)


def _refl(n):
    return _app(f"{_EQ}.refl", _NAT, n)


def _transport(a, b, equality, predicate, at_a):
    return _app(
        f"{_EQ}.elim.0", _NAT, a,
        _lambda(_NAT, lambda x: _lambda(_nat_eq(a, x), lambda _: predicate(x))),
        at_a, b, equality,
    )


def _left(a, b, value):
    return _app(f"{_OR}.left", a, b, value)


def _right(a, b, value):
    return _app(f"{_OR}.right", a, b, value)


def _choose(a, b, result, yes, no, value):
    return _app(
        f"{_OR}.elim.0", a, b, _lambda(_or(a, b), lambda _: result),
        _lambda(a, yes), _lambda(b, no), value,
    )


def _lt_boundary(a, b):
    return _or(_below(a, b), _nat_eq(a, b))


def _boundary_claim(b):
    return _pi(_NAT, lambda a: _arrow(_below(a, _succ(b)), _lt_boundary(a, b)))


def _boundary():
    def base(a):
        return _app(
            "Nat.rec0", _lambda(_NAT, lambda n: _arrow(_below(n, _succ(_ZERO)), _lt_boundary(n, _ZERO))),
            _lambda(_UNIT, lambda _: _right(_below(_ZERO, _ZERO), _nat_eq(_ZERO, _ZERO), _refl(_ZERO))),
            _lambda(_NAT, lambda n: _lambda(
                _arrow(_below(n, _succ(_ZERO)), _lt_boundary(n, _ZERO)),
                lambda _: _lambda(_EMPTY, lambda bad: _absurd(_lt_boundary(_succ(n), _ZERO), bad)),
            )),
            a,
        )

    def step(k, ih):
        def zero():
            return _lambda(_UNIT, lambda _: _left(_below(_ZERO, _succ(k)), _nat_eq(_ZERO, _succ(k)), _TT))

        def lift_boundary(n, before):
            s, t = _succ(n), _succ(k)
            return _choose(
                _below(n, k), _nat_eq(n, k), _lt_boundary(s, t),
                lambda lt: _left(_below(s, t), _nat_eq(s, t), lt),
                lambda eq: _right(
                    _below(s, t), _nat_eq(s, t),
                    _transport(n, k, eq, lambda x: _nat_eq(s, _succ(x)), _refl(s)),
                ),
                _app(ih, n, before),
            )

        return _lambda(_NAT, lambda a: _nat_induct(
            lambda n: _arrow(_below(n, _succ(_succ(k))), _lt_boundary(n, _succ(k))),
            zero(), lambda n, _: _lambda(_below(n, _succ(k)), lambda before: lift_boundary(n, before)),
            a,
        ))

    return _theorem(
        "Nat.ltBoundary", _pi(_NAT, _boundary_claim),
        _lambda(_NAT, lambda b: _nat_induct(
            _boundary_claim, _lambda(_NAT, base), step, b,
        )),
    )


def _no_before(p, n):
    return _pi(_NAT, lambda m: _arrow(_below(m, n), _not(_app(p, m))))


def _least_body(p, n):
    return _app(_AND, _app(p, n), _no_before(p, n))


def _least(p):
    return _app(_EXISTS, _NAT, _lambda(_NAT, lambda n: _least_body(p, n)))


def _introduce_least(p, n, at_n, earlier):
    return _app(
        f"{_EXISTS}.intro", _NAT, _lambda(_NAT, lambda m: _least_body(p, m)), n,
        _app(f"{_AND}.intro", _app(p, n), _no_before(p, n), at_n, earlier),
    )


def _decides(p):
    return _pi(_NAT, lambda n: _or(_app(p, n), _not(_app(p, n))))


def _search_result(p, bound):
    return _or(_least(p), _no_before(p, bound))


def _search(p, decided, bound):
    def step(n, result):
        next_bound = _succ(n)
        output = _search_result(p, next_bound)

        def extend(earlier):
            def skip(not_at_n):
                def reject(m):
                    return _lambda(_below(m, next_bound), lambda below: _choose(
                        _below(m, n), _nat_eq(m, n), _not(_app(p, m)),
                        lambda before: _app(earlier, m, before),
                        lambda eq: _app("Nat.rejectEqual", p, m, n, eq, not_at_n),
                        _app("Nat.ltBoundary", n, m, below),
                    ))

                return _right(_least(p), _no_before(p, next_bound), _lambda(_NAT, reject))

            at_n = _app(p, n)
            return _choose(
                at_n, _not(at_n), output,
                lambda witness: _left(_least(p), _no_before(p, next_bound), _introduce_least(p, n, witness, earlier)),
                skip, _app(decided, n),
            )

        return _choose(
            _least(p), _no_before(p, n), output,
            lambda candidate: _left(_least(p), _no_before(p, next_bound), candidate),
            extend, result,
        )

    return _nat_induct(
        lambda edge: _search_result(p, edge),
        _right(_least(p), _no_before(p, _ZERO), _lambda(
            _NAT, lambda m: _lambda(_EMPTY, lambda bad: _absurd(_not(_app(p, m)), bad)),
        )),
        step, bound,
    )


def _reject_equal():
    def claim(p, m, n):
        return _arrow(_nat_eq(m, n), _arrow(_not(_app(p, n)), _not(_app(p, m))))

    def proof(p, m, n):
        return _lambda(_nat_eq(m, n), lambda eq: _transport(
            m, n, eq, lambda x: _arrow(_not(_app(p, x)), _not(_app(p, m))),
            _lambda(_not(_app(p, m)), lambda reject: reject),
        ))

    return _theorem(
        "Nat.rejectEqual",
        _pi(_PREDICATE, lambda p: _pi(_NAT, lambda m: _pi(_NAT, lambda n: claim(p, m, n)))),
        _lambda(_PREDICATE, lambda p: _lambda(_NAT, lambda m: _lambda(_NAT, lambda n: proof(p, m, n)))),
    )


def _search_theorem():
    return _theorem(
        "Nat.searchPrefix",
        _pi(_PREDICATE, lambda p: _arrow(_decides(p), _pi(_NAT, lambda n: _search_result(p, n)))),
        _lambda(_PREDICATE, lambda p: _lambda(
            _decides(p), lambda decide: _lambda(_NAT, lambda n: _search(p, decide, n)),
        )),
    )


def _bounded_least():
    def claim(p):
        return _arrow(_decides(p), _pi(_NAT, lambda witness: _arrow(_app(p, witness), _least(p))))

    def proof(p, decide, witness):
        return _lambda(_app(p, witness), lambda at_witness: _choose(
            _least(p), _no_before(p, witness), _least(p),
            lambda earlier: earlier,
            lambda none_earlier: _introduce_least(p, witness, at_witness, none_earlier),
            _app("Nat.searchPrefix", p, decide, witness),
        ))

    return _theorem(
        "Nat.boundedLeast", _pi(_PREDICATE, claim),
        _lambda(_PREDICATE, lambda p: _lambda(
            _decides(p), lambda decide: _lambda(_NAT, lambda witness: proof(p, decide, witness)),
        )),
    )


def _bounded_least_declarations():
    """Use the common Prelude's False, Or, And, Eq and Exists at sort zero."""
    return [
        _curried_definition("Nat.lt", (_NAT, _NAT), _U0, _nat_order),
        _boundary(),
        _reject_equal(),
        _search_theorem(),
        _bounded_least(),
    ]
