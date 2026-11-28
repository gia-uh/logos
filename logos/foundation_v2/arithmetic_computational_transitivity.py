"""Checked composition for the compact computational comparator.

Reusable proof terms for the *computational* order only: every lemma here
mentions ``Order.comparison``, ``Order.lex`` and the signed comparator, never
the nominal ``Int.lt`` relation. The nominal provider keeps its own names.

The construction follows the shape of the compact digit structure rather than
substitution in a nominal relation. A comparison result is carried together
with its equation (``Order.tag``), and ``Order.tagLex`` composes two results
through the lexicographic tie-break that ``Order.lex`` implements. The
``more``/``more`` boundary of ``Positive.compare`` is exposed once as
``Positive.compareMoreMore`` and consumed once as ``Positive.outerTag``, so
the expensive conversion of a stuck comparison is paid once per declaration
rather than once per induction step.

Measured with the frozen checker (SHA-256 ``9a6f0cd7…``) on the provider at
``0a4d5df``: the order provider base is 46,228 work units, the ``more``/``more``
unfold is 25,056, and ``Positive.outerTag`` is 75,956 on top of it.

The composed-tag target ``Positive.outerTagOfTag`` is *inhabited cheaply* by
``Order.classify``: every comparison result carries one of three tags by
three-branch elimination. A nested tag-recursion encoding of the same target
was measured at 419,789 work units, but that is a cost of that encoding, not
of the proposition. Classification proves nothing about composition or
transitivity; the signed row is not delivered here.
"""

from .arithmetic import _app, _arrow, _inductive, _lambda, _pi, _theorem
from .arithmetic_compact import _DIGIT, _INT, _MAGNITUDE, _POSITIVE, _digit
from .arithmetic_induction import _eq, _refl, _transport
from .arithmetic_order import _CMP, _EQ, _GT, _LT

_P = _POSITIVE
_D = _DIGIT


def _tag(p):
    return _app("Order.tag", p)


def _tag_less(p, proof):
    return _app("Order.tag.less", p, proof)


def _tag_equal(p, proof):
    return _app("Order.tag.equal", p, proof)


def _tag_greater(p, proof):
    return _app("Order.tag.greater", p, proof)


def _tag_cases(p, result, value, less, equal, greater):
    return _app(
        "Order.tag.rec0", p, _lambda(_tag(p), lambda _: result),
        less, equal, greater, value,
    )


def _symm(a, b, path):
    return _app(
        "logic.Eq.0.elim.0", _CMP, a,
        _lambda(_CMP, lambda x: _lambda(_eq(_CMP, a, x), lambda _: _eq(_CMP, x, a))),
        _refl(_CMP, a), b, path,
    )


def _trans(a, b, c, first, second):
    return _app("Order.cmpTrans", a, b, c, first, second)


def _congr(a, b, function, path):
    return _app("Order.cmpCongr", a, b, function, path)


def _tag_inductive():
    block = _inductive("Order.tag", [
        ("Order.tag.less", (_eq(_CMP, {"tag": "var", "index": 0}, _LT),), ()),
        ("Order.tag.equal", (_eq(_CMP, {"tag": "var", "index": 0}, _EQ),), ()),
        ("Order.tag.greater", (_eq(_CMP, {"tag": "var", "index": 0}, _GT),), ()),
    ], eliminators=(0,))
    block["parameters"] = [_CMP]
    return block


def _classify(less_tag="Order.tag.less"):
    """Every comparison result is one of the three tagged values.

    This is classification only: the tag carries the equation but says nothing
    about how two comparisons compose. ``less_tag`` exists so a test can build
    the wrong-branch mutant that the checker must reject.
    """

    def proof(value):
        return _app(
            "Order.comparison.rec0", _lambda(_CMP, lambda x: _tag(x)),
            _app(less_tag, _LT, _refl(_CMP, _LT)),
            _app("Order.tag.equal", _EQ, _refl(_CMP, _EQ)),
            _app("Order.tag.greater", _GT, _refl(_CMP, _GT)),
            value,
        )

    return _theorem(
        "Order.classify",
        _pi(_CMP, lambda value: _tag(value)),
        _lambda(_CMP, proof),
    )


def _comparison_trans():
    def claim(a, b, c):
        return _arrow(_eq(_CMP, a, b), _arrow(_eq(_CMP, b, c), _eq(_CMP, a, c)))

    def proof(a, b, c):
        return _lambda(_eq(_CMP, a, b), lambda first: _lambda(
            _eq(_CMP, b, c), lambda second: _transport(
                _CMP, b, c, second, lambda x: _eq(_CMP, a, x), first,
            ),
        ))

    return _theorem(
        "Order.cmpTrans",
        _pi(_CMP, lambda a: _pi(_CMP, lambda b: _pi(_CMP, lambda c: claim(a, b, c)))),
        _lambda(_CMP, lambda a: _lambda(_CMP, lambda b: _lambda(_CMP, lambda c: proof(a, b, c)))),
    )


def _comparison_congruence():
    def claim(a, b, function):
        return _arrow(_eq(_CMP, a, b), _eq(_CMP, _app(function, a), _app(function, b)))

    def proof(a, b, function):
        return _lambda(_eq(_CMP, a, b), lambda path: _transport(
            _CMP, a, b, path,
            lambda x: _eq(_CMP, _app(function, a), _app(function, x)),
            _refl(_CMP, _app(function, a)),
        ))

    return _theorem(
        "Order.cmpCongr",
        _pi(_CMP, lambda a: _pi(_CMP, lambda b: _pi(
            _pi(_CMP, lambda _: _CMP), lambda function: claim(a, b, function),
        ))),
        _lambda(_CMP, lambda a: _lambda(_CMP, lambda b: _lambda(
            _pi(_CMP, lambda _: _CMP), lambda function: proof(a, b, function),
        ))),
    )


def _lex_value(p, q):
    return _app("Order.lex", p, q)


def _tag_lex():
    def claim(p, q):
        return _arrow(_tag(p), _arrow(_tag(q), _tag(_lex_value(p, q))))

    def less_case(p, q):
        return _lambda(_eq(_CMP, p, _LT), lambda path: _tag_less(
            _lex_value(p, q),
            _transport(
                _CMP, _LT, p, _symm(p, _LT, path),
                lambda x: _eq(_CMP, _lex_value(x, q), _LT),
                _refl(_CMP, _LT),
            ),
        ))

    def greater_case(p, q):
        return _lambda(_eq(_CMP, p, _GT), lambda path: _tag_greater(
            _lex_value(p, q),
            _transport(
                _CMP, _GT, p, _symm(p, _GT, path),
                lambda x: _eq(_CMP, _lex_value(x, q), _GT),
                _refl(_CMP, _GT),
            ),
        ))

    def equal_to_second(p, q, second):
        return _lambda(_eq(_CMP, p, _EQ), lambda path: _transport(
            _CMP, q, _lex_value(p, q),
            _symm(
                _lex_value(p, q), q,
                _transport(
                    _CMP, _EQ, p, _symm(p, _EQ, path),
                    lambda x: _eq(_CMP, _lex_value(x, q), q),
                    _refl(_CMP, q),
                ),
            ),
            lambda x: _tag(x), second,
        ))

    def body(p, q):
        return _lambda(_tag(p), lambda first: _lambda(
            _tag(q), lambda second: _tag_cases(
                p, _tag(_lex_value(p, q)), first,
                less_case(p, q), equal_to_second(p, q, second), greater_case(p, q),
            ),
        ))

    return _theorem(
        "Order.tagLex",
        _pi(_CMP, lambda p: _pi(_CMP, lambda q: claim(p, q))),
        _lambda(_CMP, lambda p: _lambda(_CMP, lambda q: body(p, q))),
    )


def _digit_compare_tag():
    def claim(x, y):
        return _tag(_app("Digit.compare", x, y))

    def leaf(x, y):
        if x < y:
            name, value = "less", _LT
        elif x > y:
            name, value = "greater", _GT
        else:
            name, value = "equal", _EQ
        return _app(f"Order.tag.{name}", _app("Digit.compare", _digit(x), _digit(y)),
                    _refl(_CMP, value))

    def on_y(x):
        return _lambda(_D, lambda y: _app(
            "Digit.rec0", _lambda(_D, lambda w: claim(_digit(x), w)),
            *[leaf(x, d) for d in range(8)], y,
        ))

    return _theorem(
        "Digit.compareTag",
        _pi(_D, lambda x: _pi(_D, lambda y: claim(x, y))),
        _lambda(_D, lambda x: _app(
            "Digit.rec0", _lambda(_D, lambda w: _pi(_D, lambda y: claim(w, y))),
            *[on_y(d) for d in range(8)], x,
        )),
    )


def _positive_more_more():
    def claim(lo, hi, lb, hb):
        return _eq(
            _CMP,
            _app("Positive.compare", _app("Positive.more", lo, hi), _app("Positive.more", lb, hb)),
            _app("Order.lex", _app("Positive.compare", hi, hb), _app("Digit.compare", lo, lb)),
        )

    return _theorem(
        "Positive.compareMoreMore",
        _pi(_D, lambda lo: _pi(_P, lambda hi: _pi(_D, lambda lb: _pi(_P, lambda hb: claim(lo, hi, lb, hb))))),
        _lambda(_D, lambda lo: _lambda(_P, lambda hi: _lambda(_D, lambda lb: _lambda(_P, lambda hb: _refl(
            _CMP, _app("Order.lex", _app("Positive.compare", hi, hb), _app("Digit.compare", lo, lb)),
        ))))),
    )


def _positive_outer_tag():
    """Compose the suffix comparison with the low digit across a more/more boundary."""

    def outer(lo, hi, lb, hb):
        return _app("Positive.compare", _app("Positive.more", lo, hi), _app("Positive.more", lb, hb))

    def claim(lo, hi, lb, hb, t):
        return _arrow(
            _eq(_CMP, _app("Positive.compare", hi, hb), t),
            _eq(
                _CMP, outer(lo, hi, lb, hb),
                _app("Order.lex", t, _app("Digit.compare", lo, lb)),
            ),
        )

    def proof(lo, hi, lb, hb, t):
        low = _app("Digit.compare", lo, lb)
        inner = _app("Positive.compare", hi, hb)
        return _lambda(_eq(_CMP, inner, t), lambda path: _trans(
            outer(lo, hi, lb, hb),
            _app("Order.lex", inner, low),
            _app("Order.lex", t, low),
            _app("Positive.compareMoreMore", lo, hi, lb, hb),
            _congr(inner, t, _lambda(_CMP, lambda x: _app("Order.lex", x, low)), path),
        ))

    return _theorem(
        "Positive.outerTag",
        _pi(_D, lambda lo: _pi(_P, lambda hi: _pi(_D, lambda lb: _pi(_P, lambda hb: _pi(
            _CMP, lambda t: claim(lo, hi, lb, hb, t),
        ))))),
        _lambda(_D, lambda lo: _lambda(_P, lambda hi: _lambda(_D, lambda lb: _lambda(_P, lambda hb: _lambda(
            _CMP, lambda t: proof(lo, hi, lb, hb, t),
        ))))),
    )


def _declarations():
    return [
        _tag_inductive(),
        _classify(),
        _comparison_trans(),
        _comparison_congruence(),
        _tag_lex(),
        _digit_compare_tag(),
        _positive_more_more(),
        _positive_outer_tag(),
    ]
