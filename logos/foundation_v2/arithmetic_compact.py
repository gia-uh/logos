"""Canonical radix-8 constructors for large signed integer wire terms.

Positive magnitudes have a nonzero most significant digit. Each extension
adds one low digit, so a SHA-256 integer fits in 86 digit levels.
"""

from .arithmetic import _app, _global, _inductive

_DIGIT = _global("Digit")
_POSITIVE = _global("Positive")
_MAGNITUDE = _global("Magnitude")
_INT = _global("Int")


def _digit(value):
    return _global(f"Digit.{value}")


def _positive_literal(value):
    low_digits = []
    while value >= 8:
        value, low = divmod(value, 8)
        low_digits.append(low)
    result = _global(f"Positive.last{value}")
    for digit in reversed(low_digits):
        result = _app("Positive.more", _digit(digit), result)
    return result


def _magnitude_literal(value):
    if value == 0:
        return _global("Magnitude.zero")
    return _app("Magnitude.positive", _positive_literal(value))


def _int_literal(value):
    if value < 0:
        return _app("Int.negSucc", _magnitude_literal(-value - 1))
    return _app("Int.nonneg", _magnitude_literal(value))


def _compact_declarations():
    return [
        _inductive("Digit", [(f"Digit.{n}", (), ()) for n in range(8)], eliminators=(0, 1)),
        _inductive("Positive", [
            *[(f"Positive.last{n}", (), ()) for n in range(1, 8)],
            ("Positive.more", (_DIGIT, _POSITIVE), ()),
        ], eliminators=(0, 1)),
        _inductive("Magnitude", [
            ("Magnitude.zero", (), ()),
            ("Magnitude.positive", (_POSITIVE,), ()),
        ], eliminators=(0, 1)),
        _inductive("Int", [
            ("Int.nonneg", (_MAGNITUDE,), ()),
            ("Int.negSucc", (_MAGNITUDE,), ()),
        ], eliminators=(0, 1)),
    ]
