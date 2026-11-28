"""Checked comparisons with zero used by source branch evidence."""
from .arithmetic import _app, _arrow, _lambda, _theorem
from .arithmetic_compact import _INT, _MAGNITUDE, _POSITIVE, _int_literal, _positive
from .arithmetic_induction import _eq, _refl
from .arithmetic_order import _EMPTY, _FALSE, _TT, _UNIT, _absurd, _int_le, _int_lt
from .arithmetic_order_dual import _zero_cases

_ZERO = _int_literal(0)


def _split_nonnegative(claim, m, base, step):
    return _app("Magnitude.rec0", _lambda(_MAGNITUDE, lambda k: claim(
        _app("Int.nonneg", k),
    )), base, _lambda(_POSITIVE, lambda p: step(_app("Int.nonneg", _positive(p)))), m)


def _antisymmetry(reverse):
    def equation(n):
        return _eq(_INT, n, _ZERO) if reverse else _eq(_INT, _ZERO, n)

    def claim(n):
        lower, upper = _int_le(_ZERO, n), _int_le(n, _ZERO)
        first, second = (upper, lower) if reverse else (lower, upper)
        return _arrow(first, _arrow(second, equation(n)))

    def branch(n, nonnegative):
        left, right = (_UNIT, _EMPTY) if nonnegative != reverse else (_EMPTY, _UNIT)
        return _lambda(left, lambda a: _lambda(right, lambda b: _absurd(
            equation(n), b if nonnegative != reverse else a,
        )))

    return _zero_cases(
        f"program.zero.leAntisymm.{int(reverse)}", claim,
        lambda _, m: _split_nonnegative(claim, m, _lambda(_UNIT, lambda _: _lambda(
            _UNIT, lambda _: _refl(_INT, _ZERO),
        )), lambda n: branch(n, True)),
        lambda m: branch(_app("Int.negSucc", m), False),
    )


def _strict_to_weak(reverse):
    def limits(n):
        return (n, _ZERO) if reverse else (_ZERO, n)

    def claim(n):
        a, b = limits(n)
        return _arrow(_int_lt(a, b), _int_le(a, b))

    def branch(n, allowed):
        if allowed:
            return _lambda(_UNIT, lambda _: _TT)
        return _lambda(_EMPTY, lambda bad: _absurd(_int_le(*limits(n)), bad))

    return _zero_cases(
        f"program.zero.ltToLe.{int(reverse)}", claim,
        lambda _, m: _split_nonnegative(claim, m, branch(_ZERO, False), lambda n: branch(n, not reverse)),
        lambda m: branch(_app("Int.negSucc", m), reverse),
    )


def _trichotomy():
    def parts(n):
        before, after = _int_lt(_ZERO, n), _int_lt(n, _ZERO)
        equal = _eq(_INT, _ZERO, n)
        return before, equal, after

    def claim(n):
        before, equal, after = parts(n)
        return _app("logic.Or.0.0", before, _app("logic.Or.0.0", equal, after))

    def branch(n, alternative):
        before, equal, after = parts(n)
        tail = _app("logic.Or.0.0", equal, after)
        if alternative == 0:
            return _app("logic.Or.0.0.left", before, tail, _TT)
        if alternative == 1:
            chosen = _app("logic.Or.0.0.left", equal, after, _refl(_INT, _ZERO))
        else:
            chosen = _app("logic.Or.0.0.right", equal, after, _TT)
        return _app("logic.Or.0.0.right", before, tail, chosen)

    return _zero_cases(
        "program.zero.ltTrichotomy", claim,
        lambda _, m: _split_nonnegative(claim, m, branch(_ZERO, 1), lambda n: branch(n, 0)),
        lambda m: branch(_app("Int.negSucc", m), 2),
    )


def _zero_comparison_declarations():
    reflexive_lt = _int_lt(_ZERO, _ZERO)
    irreflexive = _theorem("program.zero.ltIrrefl", _arrow(reflexive_lt, _FALSE),
                           _lambda(reflexive_lt, lambda bad: _absurd(_FALSE, bad)))
    return [
        _antisymmetry(False), _antisymmetry(True), _strict_to_weak(False), _strict_to_weak(True),
        _trichotomy(), irreflexive,
    ]
