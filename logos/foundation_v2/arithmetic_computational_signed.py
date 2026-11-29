"""Signed transitivity for the compact computational comparator.

The positive rung is the checked ``Positive.compareChain`` import: for arbitrary
radix-8 positives it gives an ``Order.chain`` of ``Positive.compare`` results.
``Order.chainAcceptLt`` reads that chain only at the ``less``/``less`` corner.
``Magnitude.compareChain`` lifts the positive chain through the zero/positive
shapes of ``Magnitude.compare``, and ``Magnitude.ltTrans`` is its strict
projection.  ``lt_trans`` then dispatches on the two ``Int`` constructors.
Same-sign pairs reduce to magnitude comparison (the negative/negative case
reverses both arguments); a comparison against a nonnegative is decided by the
sign alone, and the remaining mixed cases are absurd because one hypothesis
compares against ``greater``.

``Int.lt`` is the computational relation already registered by
``arithmetic_order``: ``accept (Int.compare a b)``.  No nominal relation is used
and no postulate is introduced.
"""

from .arithmetic import _app, _arrow, _lambda, _pi, _theorem
from .arithmetic_compact import _INT, _MAGNITUDE, _POSITIVE
from .arithmetic_computational_lex import (
    _CHAIN_TRIPLES, _chain, _declarations as _lex_declarations, _nested,
)
from .arithmetic_order import (
    _CMP, _EMPTY, _TT, _UNIT, _absurd, _accept_le, _accept_lt,
)


def _int_lt(a, b):
    return _app("Int.lt", a, b)


def _magnitude_compare(a, b):
    return _app("Magnitude.compare", a, b)


def _nonneg(value):
    return _app("Int.nonneg", value)


def _neg_succ(value):
    return _app("Int.negSucc", value)


def _chain_accept_term(p, q, r, value):
    """Eliminate a chain at ``less``/``less``; the result type is ``accept_lt r``."""

    def result_type(rr):
        return _UNIT if rr["id"] == "Order.less" else _EMPTY

    def claim(pp, qq, rr):
        return _arrow(_accept_lt(pp), _arrow(_accept_lt(qq), _accept_lt(rr)))

    def method(pp, qq, rr):
        if pp["id"] == "Order.less" and qq["id"] == "Order.less":
            return _lambda(_accept_lt(pp), lambda _: _lambda(
                _accept_lt(qq), lambda _: _TT,
            ))
        if pp["id"] != "Order.less":
            return _lambda(_accept_lt(pp), lambda bad: _lambda(
                _accept_lt(qq), lambda _: _absurd(result_type(rr), bad),
            ))
        return _lambda(_accept_lt(pp), lambda _: _lambda(
            _accept_lt(qq), lambda bad: _absurd(result_type(rr), bad),
        ))

    motive = _lambda(_CMP, lambda pp: _lambda(_CMP, lambda qq: _lambda(_CMP, lambda rr:
        _lambda(_chain(pp, qq, rr), lambda _: claim(pp, qq, rr)))))
    methods = [method(p0, q0, r0) for _, (p0, q0, r0) in _CHAIN_TRIPLES]
    return _app("Order.chain.rec0", motive, *methods, p, q, r, value)


def _magnitude_chain_term(x, y, z):
    def claim(a, b, c):
        return _chain(
            _magnitude_compare(a, b), _magnitude_compare(b, c),
            _magnitude_compare(a, c),
        )

    return _app(
        "Magnitude.rec0",
        _lambda(_MAGNITUDE, lambda xx: claim(xx, y, z)),
        _app("Magnitude.compareChainZero", y, z),
        _lambda(_POSITIVE, lambda positive: _app(
            "Magnitude.compareChainPositive", positive, y, z,
            _lambda(_POSITIVE, lambda py: _lambda(_POSITIVE, lambda pz: _app(
                "Positive.compareChain", positive, py, pz,
            ))),
        )),
        x,
    )


def _magnitude_lt_trans():
    def claim(x, y, z):
        return _arrow(
            _accept_lt(_magnitude_compare(x, y)),
            _arrow(_accept_lt(_magnitude_compare(y, z)), _accept_lt(_magnitude_compare(x, z))),
        )

    def proof(x, y, z):
        return _lambda(_accept_lt(_magnitude_compare(x, y)), lambda first: _lambda(
            _accept_lt(_magnitude_compare(y, z)), lambda second: _app(
                _chain_accept_term(
                    _magnitude_compare(x, y), _magnitude_compare(y, z),
                    _magnitude_compare(x, z), _magnitude_chain_term(x, y, z),
                ),
                first, second,
            ),
        ))

    return _theorem(
        "Magnitude.ltTrans",
        _nested(_pi, [_MAGNITUDE] * 3, claim),
        _nested(_lambda, [_MAGNITUDE] * 3, proof),
    )


def _lt_trans():
    def claim(a, b, c):
        return _arrow(_int_lt(a, b), _arrow(_int_lt(b, c), _int_lt(a, c)))

    def leaf(shape_a, shape_b, shape_c, a_term, b_term, c_term, x, y, z):
        first_type = _int_lt(a_term, b_term)
        second_type = _int_lt(b_term, c_term)
        goal = _int_lt(a_term, c_term)
        if shape_a == "nonneg" and shape_b == "nonneg":
            if shape_c == "nonneg":
                return _lambda(first_type, lambda first: _lambda(
                    second_type, lambda second: _app(
                        "Magnitude.ltTrans", x, y, z, first, second,
                    ),
                ))
            # nonnegative < negative compares greater, so both the second
            # hypothesis and the goal are empty.
            return _lambda(first_type, lambda _: _lambda(
                second_type, lambda bad: bad,
            ))
        if shape_a == "nonneg" and shape_b == "neg":
            if shape_c == "neg":
                # nonnegative < negative compares greater, so the first
                # hypothesis and the goal are empty.
                return _lambda(first_type, lambda bad: _lambda(
                    second_type, lambda _: bad,
                ))
            return _lambda(first_type, lambda bad: _lambda(
                second_type, lambda _: _absurd(goal, bad),
            ))
        if shape_a == "neg" and shape_b == "nonneg":
            if shape_c == "nonneg":
                # negative < nonnegative is decided by the signs alone.
                return _lambda(first_type, lambda first: _lambda(
                    second_type, lambda _: first,
                ))
            # negative < nonnegative is less, but nonnegative < negative is greater.
            return _lambda(first_type, lambda _: _lambda(
                second_type, lambda bad: _absurd(goal, bad),
            ))
        if shape_a == "neg" and shape_b == "neg":
            if shape_c == "nonneg":
                # negative < nonnegative is decided by the signs alone.
                return _lambda(first_type, lambda _: _lambda(
                    second_type, lambda second: second,
                ))
            return _lambda(first_type, lambda first: _lambda(
                second_type, lambda second: _app(
                    "Magnitude.ltTrans", z, y, x, second, first,
                ),
            ))
        raise AssertionError("unreachable Int shape")

    def c_methods(shape_a, shape_b, a_term, b_term, x, y):
        def nonneg(z):
            return leaf(shape_a, shape_b, "nonneg", a_term, b_term, _nonneg(z), x, y, z)

        def neg(z):
            return leaf(shape_a, shape_b, "neg", a_term, b_term, _neg_succ(z), x, y, z)

        return _lambda(_MAGNITUDE, nonneg), _lambda(_MAGNITUDE, neg)

    def c_recursor(shape_a, shape_b, a_term, b_term, x, y):
        nonneg_method, neg_method = c_methods(shape_a, shape_b, a_term, b_term, x, y)
        return _lambda(_INT, lambda cc: _app(
            "Int.rec0",
            _lambda(_INT, lambda ccc: claim(a_term, b_term, ccc)),
            nonneg_method, neg_method, cc,
        ))

    def b_methods(shape_a, a_term, x):
        def nonneg(y):
            return c_recursor(shape_a, "nonneg", a_term, _nonneg(y), x, y)

        def neg(y):
            if shape_a != "nonneg":
                return c_recursor(shape_a, "neg", a_term, _neg_succ(y), x, y)
            # Nonnegative < negative compares greater for every c, so the
            # first hypothesis is empty and no c recursor is needed.
            b_term = _neg_succ(y)
            return _lambda(_INT, lambda cc: _lambda(_int_lt(a_term, b_term), lambda bad: _lambda(
                _int_lt(b_term, cc), lambda _: _absurd(_int_lt(a_term, cc), bad),
            )))

        return _lambda(_MAGNITUDE, nonneg), _lambda(_MAGNITUDE, neg)

    def b_recursor(shape_a, a_term, x):
        nonneg_method, neg_method = b_methods(shape_a, a_term, x)
        return _lambda(_INT, lambda bb: _app(
            "Int.rec0",
            _lambda(_INT, lambda bbb: _pi(_INT, lambda cc: claim(a_term, bbb, cc))),
            nonneg_method, neg_method, bb,
        ))

    def a_methods():
        def nonneg(x):
            return b_recursor("nonneg", _nonneg(x), x)

        def neg(x):
            return b_recursor("neg", _neg_succ(x), x)

        return _lambda(_MAGNITUDE, nonneg), _lambda(_MAGNITUDE, neg)

    def recursor():
        nonneg_method, neg_method = a_methods()
        return _lambda(_INT, lambda aa: _app(
            "Int.rec0",
            _lambda(_INT, lambda aaa: _pi(_INT, lambda bb: _pi(
                _INT, lambda cc: claim(aaa, bb, cc),
            ))),
            nonneg_method, neg_method, aa,
        ))

    def proof(a, b, c):
        return _app(recursor(), a, b, c)

    return _theorem(
        "lt_trans",
        _nested(_pi, [_INT] * 3, claim),
        _nested(_lambda, [_INT] * 3, proof),
    )


def _accept_for(kind):
    return _accept_lt if kind == "lt" else _accept_le


def _inhabited(kind, comparison):
    if comparison["id"] == "Order.greater":
        return False
    return kind == "le" or comparison["id"] == "Order.less"


def _accept_claim(kinds, pp, qq, rr):
    first_accept, second_accept, goal_accept = (_accept_for(kind) for kind in kinds)
    return _arrow(first_accept(pp), _arrow(second_accept(qq), goal_accept(rr)))


def _corner_accept_method(kinds, pp, qq, rr):
    first_accept, second_accept, goal_accept = (_accept_for(kind) for kind in kinds)
    first_type = first_accept(pp)
    second_type = second_accept(qq)
    goal_live = _inhabited(kinds[2], rr)
    if not _inhabited(kinds[0], pp):
        if not goal_live:
            return _lambda(first_type, lambda bad: _lambda(second_type, lambda _: bad))
        return _lambda(first_type, lambda bad: _lambda(
            second_type, lambda _: _absurd(goal_accept(rr), bad)))
    if not _inhabited(kinds[1], qq):
        if not goal_live:
            return _lambda(first_type, lambda _: _lambda(second_type, lambda bad: bad))
        return _lambda(first_type, lambda _: _lambda(
            second_type, lambda bad: _absurd(goal_accept(rr), bad)))
    return _lambda(first_type, lambda _: _lambda(second_type, lambda _: _TT))


def _chain_accept_term_as(kinds, p, q, r, value):
    def claim(pp, qq, rr):
        return _accept_claim(kinds, pp, qq, rr)

    motive = _lambda(_CMP, lambda pp: _lambda(_CMP, lambda qq: _lambda(_CMP, lambda rr:
        _lambda(_chain(pp, qq, rr), lambda _: claim(pp, qq, rr)))))
    methods = [_corner_accept_method(kinds, p0, q0, r0)
               for _, (p0, q0, r0) in _CHAIN_TRIPLES]
    return _app("Order.chain.rec0", motive, *methods, p, q, r, value)


def _magnitude_trans(identifier, kinds):
    first_accept, second_accept, goal_accept = (_accept_for(kind) for kind in kinds)

    def claim(x, y, z):
        return _arrow(
            first_accept(_magnitude_compare(x, y)),
            _arrow(second_accept(_magnitude_compare(y, z)),
                   goal_accept(_magnitude_compare(x, z))),
        )

    def proof(x, y, z):
        p = _magnitude_compare(x, y)
        q = _magnitude_compare(y, z)
        r = _magnitude_compare(x, z)
        return _lambda(first_accept(p), lambda first: _lambda(
            second_accept(q), lambda second: _app(
                _chain_accept_term_as(kinds, p, q, r,
                                      _magnitude_chain_term(x, y, z)),
                first, second,
            ),
        ))

    return _theorem(
        identifier,
        _nested(_pi, [_MAGNITUDE] * 3, claim),
        _nested(_lambda, [_MAGNITUDE] * 3, proof),
    )


def _declarations():
    return [
        *_lex_declarations(),
        _magnitude_lt_trans(),
        _magnitude_trans("Magnitude.leLtTrans", ("le", "lt", "lt")),
        _magnitude_trans("Magnitude.ltLeTrans", ("lt", "le", "lt")),
        _lt_trans(),
    ]
