"""Propositions and checked introduction rules for integer order."""

from .arithmetic import (
    _INT, _NAT, _ZERO, _app, _arrow, _binary, _global, _inductive, _lambda,
    _pi, _succ, _theorem, _universe,
)

_UNIT = _global("Order.unit")
_TT = _global("Order.tt")
_EMPTY = _global("Order.empty")
_U0 = _universe()


def _nat_le(a, b):
    return _app("Nat.le", a, b)


def _int_le(a, b):
    return _app("Int.le", a, b)


def _int_lt(a, b):
    return _app("Int.lt", a, b)


def _absurd(type_, proof):
    return _app("Order.empty.rec0", _lambda(_EMPTY, lambda _: type_), proof)


def _nat_induct(motive, zero, step, n, *, sort=0):
    return _app(
        f"Nat.rec{sort}", _lambda(_NAT, motive), zero,
        _lambda(_NAT, lambda k: _lambda(motive(k), lambda ih: step(k, ih))), n,
    )


def _nat_split(motive, zero, successor, n, *, sort=0):
    return _nat_induct(motive, zero, lambda k, _: successor(k), n, sort=sort)


def _int_split(motive, nonneg, negative, value, *, sort=0):
    return _app(
        f"Int.rec{sort}", _lambda(_INT, motive),
        _lambda(_NAT, nonneg), _lambda(_NAT, negative), value,
    )


def _nat_le_body(a, b):
    comparison = _arrow(_NAT, _U0)

    def step(_, previous):
        return _lambda(_NAT, lambda n: _nat_split(
            lambda _: _U0, _EMPTY, lambda k: _app(previous, k), n, sort=1,
        ))

    return _app(
        _nat_induct(
            lambda _: comparison, _lambda(_NAT, lambda _: _UNIT), step, a, sort=1,
        ),
        b,
    )


def _int_order_body(a, b, *, strict):
    compare = (lambda x, y: _nat_le(_succ(x), y)) if strict else _nat_le
    return _int_split(
        lambda _: _U0,
        lambda n: _int_split(lambda _: _U0, lambda m: compare(n, m), lambda _: _EMPTY, b, sort=1),
        lambda n: _int_split(lambda _: _U0, lambda _: _UNIT, lambda m: compare(m, n), b, sort=1),
        a, sort=1,
    )


def _nat_le_refl():
    return _theorem(
        "Nat.leRefl", _pi(_NAT, lambda n: _nat_le(n, n)),
        _lambda(_NAT, lambda n: _nat_induct(
            lambda k: _nat_le(k, k), _TT, lambda _, ih: ih, n,
        )),
    )


def _int_le_refl():
    return _theorem(
        "le_refl", _pi(_INT, lambda a: _int_le(a, a)),
        _lambda(_INT, lambda a: _int_split(
            lambda x: _int_le(x, x),
            lambda n: _app("Nat.leRefl", n),
            lambda n: _app("Nat.leRefl", n),
            a,
        )),
    )


def _order_declarations():
    return [
        _inductive("Order.unit", [("Order.tt", (), ())]),
        _inductive("Order.empty", []),
        _binary("Nat.le", _NAT, _arrow(_NAT, _arrow(_NAT, _U0)), _nat_le_body),
        _binary(
            "Int.le", _INT, _arrow(_INT, _arrow(_INT, _U0)),
            lambda a, b: _int_order_body(a, b, strict=False),
        ),
        _binary(
            "Int.lt", _INT, _arrow(_INT, _arrow(_INT, _U0)),
            lambda a, b: _int_order_body(a, b, strict=True),
        ),
        _nat_le_refl(),
        _int_le_refl(),
    ]
