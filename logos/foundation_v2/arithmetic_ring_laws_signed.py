"""Commutativity of the compact signed addition dispatch."""

from .arithmetic import _INT, _app, _arrow, _global, _lambda, _pi, _theorem, _universe
from .arithmetic_compact import _MAGNITUDE, _MAGNITUDE_DIFFERENCE, _MAGNITUDE_SUM
from .arithmetic_induction import _eq, _refl, _transport


def _congruence():
    def arguments(make, build):
        return make(_universe(), lambda a: make(_universe(), lambda b: make(
            _arrow(a, b), lambda f: make(a, lambda x: make(a, lambda y: build(a, b, f, x, y))),
        )))

    def claim(a, b, f, x, y):
        return _arrow(_eq(a, x, y), _eq(b, _app(f, x), _app(f, y)))

    def proof(a, b, f, x, y):
        return _lambda(_eq(a, x, y), lambda path: _transport(
            a, x, y, path, lambda value: _eq(b, _app(f, x), _app(f, value)), _refl(b, _app(f, x)),
        ))

    return _theorem("Ring.congruence", arguments(_pi, claim), arguments(_lambda, proof))


def _signed_general_commutativity():
    nonneg = _global("Int.nonneg")
    negative = _global("Int.negSucc")

    def commutative(add):
        return _pi(_MAGNITUDE, lambda x: _pi(_MAGNITUDE, lambda y: _eq(
            _MAGNITUDE, _app(add, x, y), _app(add, y, x),
        )))

    def claim(add, subtract, a, b):
        return _eq(_INT, _app("Int.addGeneralByStrategy", add, subtract, a, b),
                   _app("Int.addGeneralByStrategy", add, subtract, b, a))

    def result(add, subtract):
        return _pi(_INT, lambda a: _pi(_INT, lambda b: claim(add, subtract, a, b)))

    def proof(add, subtract, commute, a):
        def congruence(f, x, y):
            return _app("Ring.congruence", _MAGNITUDE, _INT, f,
                        _app(add, x, y), _app(add, y, x), _app(commute, x, y))

        def methods(x, positive, b):
            first = _app(nonneg if positive else negative, x)
            return _app(
                "Int.rec0", _lambda(_INT, lambda i: claim(add, subtract, first, i)),
                _lambda(_MAGNITUDE, lambda y: congruence(nonneg, x, y) if positive
                        else _refl(_INT, _app("Int.pred", _app(subtract, y, x)))),
                _lambda(_MAGNITUDE, lambda y: _refl(_INT, _app("Int.pred", _app(subtract, x, y)))
                        if positive else congruence(
                            _lambda(_MAGNITUDE, lambda m: _app(negative, _app("Magnitude.succ", m))), x, y,
                        )),
                b,
            )

        return _app(
            "Int.rec0", _lambda(_INT, lambda i: _pi(_INT, lambda b: claim(add, subtract, i, b))),
            _lambda(_MAGNITUDE, lambda x: _lambda(_INT, lambda b: methods(x, True, b))),
            _lambda(_MAGNITUDE, lambda x: _lambda(_INT, lambda b: methods(x, False, b))), a,
        )

    return _theorem(
        "Ring.signedGeneralCommutativity",
        _pi(_MAGNITUDE_SUM, lambda add: _pi(
            _MAGNITUDE_DIFFERENCE, lambda subtract: _arrow(commutative(add), result(add, subtract)),
        )),
        _lambda(_MAGNITUDE_SUM, lambda add: _lambda(_MAGNITUDE_DIFFERENCE, lambda subtract: _lambda(
            commutative(add), lambda commute: _lambda(_INT, lambda a: proof(add, subtract, commute, a)),
        ))),
    )


def _signed_general_add_comm():
    """Commutativity of the concrete signed addition dispatch."""
    return _theorem(
        "Int.addGeneralComm", _pi(_INT, lambda a: _pi(_INT, lambda b: _eq(
            _INT, _app("Int.addGeneral", a, b), _app("Int.addGeneral", b, a),
        ))), _app(
            "Ring.signedGeneralCommutativity", _global("Magnitude.add"), _global("Int.difference"),
            _global("Magnitude.addComm"),
        ),
    )


def _signed_ring_declarations():
    return [_congruence(), _signed_general_commutativity(), _signed_general_add_comm()]
