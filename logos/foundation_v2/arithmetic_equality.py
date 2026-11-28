"""Propositional equality proofs over compact integers."""

from .arithmetic import _INT, _app, _int_literal, _lambda, _pi, _theorem


def _int_eq(a, b):
    return _app("logic.Eq.0", _INT, a, b)


def _eq_symm():
    def claim(a, b):
        return _pi(_int_eq(a, b), lambda _: _int_eq(b, a))

    def proof(a, b):
        return _lambda(_int_eq(a, b), lambda equality: _app(
            "logic.Eq.0.elim.0", _INT, a,
            _lambda(_INT, lambda x: _lambda(_int_eq(a, x), lambda _: _int_eq(x, a))),
            _app("logic.Eq.0.refl", _INT, a), b, equality,
        ))

    return _theorem(
        "eq_symm",
        _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: proof(a, b))),
    )


def _equality_declarations():
    """Require logic.Eq.0 with elim.0 from the shared Prelude."""
    return [_eq_symm(), _right_identity("add_zero", "Int.add", 0), _right_identity("mul_one", "Int.mul", 1)]



def _right_identity(identifier, operation, value):
    return _theorem(
        identifier,
        _pi(_INT, lambda a: _int_eq(_app(operation, a, _int_literal(value)), a)),
        _lambda(_INT, lambda a: _app("logic.Eq.0.refl", _INT, a)),
    )
