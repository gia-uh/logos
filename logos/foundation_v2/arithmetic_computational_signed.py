"""Signed transitivity for the compact computational comparator.

The positive rung is the checked ``Positive.compareChain`` import: for arbitrary
radix-8 positives it gives an ``Order.chain`` of ``Positive.compare`` results.
``Magnitude.compareChain`` lifts it through the zero/positive shapes of
``Magnitude.compare``; ``Magnitude.ltTrans``, ``Magnitude.leLtTrans`` and
``Magnitude.ltLeTrans`` project it at the strict and mixed magnitude laws.

``Int.compareChain`` is the single signed chain theorem:

    chain (Int.compare a b) (Int.compare b c) (Int.compare a c).

The all-nonnegative shape is ``Magnitude.compareChain``; the all-negative shape
is the same provider at ``z y x`` with ``Order.chainSwap`` (the checked wire
lemma that exchanges the first two comparisons).  Each of the six mixed sign
shapes has two fixed comparisons and one arbitrary magnitude comparison, so the
proof examines only that free comparison and returns the matching
``Order.chain`` constructor; the magnitude chain is never unfolded per case.

``le_lt_trans`` and ``lt_le_trans`` project ``Int.compareChain`` through a
13-corner accept law.  ``le_trans`` uses the eight ``Int`` sign shapes directly:
the all-nonnegative and all-negative corners read ``Magnitude.compareChain``
through ``Order.chainAcceptLe``, and the mixed corners are decided by the fixed
signs.  ``lt_trans`` keeps its own eight-shape dispatch.

``Int.lt`` and ``Int.le`` are the computational relations already registered by
``arithmetic_order``: ``accept (Int.compare a b)``.  No nominal relation is used
and no postulate is introduced.
"""

from .arithmetic import _app, _arrow, _global, _lambda, _pi, _theorem
from .arithmetic_compact import _INT, _MAGNITUDE, _POSITIVE
from .arithmetic_computational_lex import (
    _CHAIN_NAME, _CHAIN_TRIPLES, _chain,
    _declarations as _lex_declarations, _nested,
)
from .arithmetic_order import (
    _CMP, _EMPTY, _EQ, _GT, _LT, _TT, _UNIT, _absurd, _accept_le, _accept_lt,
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


def _chain_swap_term(p, q, r, value):
    """Inline ``chain p q r -> chain q p r`` without a separate declaration."""

    def method(p0, q0, r0):
        return _global(_CHAIN_NAME[(q0["id"], p0["id"], r0["id"])])

    motive = _lambda(_CMP, lambda pp: _lambda(_CMP, lambda qq: _lambda(_CMP, lambda rr:
        _lambda(_chain(pp, qq, rr), lambda _: _chain(qq, pp, rr)))))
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


def _magnitude_compare_chain():
    def claim(x, y, z):
        return _chain(
            _magnitude_compare(x, y), _magnitude_compare(y, z),
            _magnitude_compare(x, z),
        )

    return _theorem(
        "Magnitude.compareChain",
        _nested(_pi, [_MAGNITUDE] * 3, claim),
        _nested(_lambda, [_MAGNITUDE] * 3, _magnitude_chain_term),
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
                "Order.chainAcceptLt",
                _magnitude_compare(x, y), _magnitude_compare(y, z),
                _magnitude_compare(x, z),
                _app("Magnitude.compareChain", x, y, z),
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


_NONNEG = "nonneg"
_NEG = "neg"


def _sign_compare(left_sign, left, right_sign, right):
    if left_sign == _NONNEG and right_sign == _NONNEG:
        return ("mag", left, right)
    if left_sign == _NEG and right_sign == _NEG:
        return ("mag", right, left)
    if left_sign == _NONNEG:
        return ("fixed", _GT, None)
    return ("fixed", _LT, None)


def _comparison_term(descriptor):
    kind, first, second = descriptor
    return _magnitude_compare(first, second) if kind == "mag" else first


def _int_chain_leaf(sa, sb, sc, x, y, z):
    """One sign shape: build ``chain (compare a b) (compare b c) (compare a c)``."""

    ab = _sign_compare(sa, x, sb, y)
    bc = _sign_compare(sb, y, sc, z)
    ac = _sign_compare(sa, x, sc, z)
    descriptors = (ab, bc, ac)
    free = [index for index, item in enumerate(descriptors) if item[0] == "mag"]
    if len(free) == 3:
        if sa == _NONNEG:
            return _app("Magnitude.compareChain", x, y, z)
        # All negative: the provider at ``z y x`` is ``chain bc ab ac``; the
        # first two comparisons commute.
        return _chain_swap_term(
            _comparison_term(bc), _comparison_term(ab), _comparison_term(ac),
            _app("Magnitude.compareChain", z, y, x),
        )
    index = free[0]

    def chain_at(value):
        parts = [value if position == index else _comparison_term(item)
                 for position, item in enumerate(descriptors)]
        return _chain(*parts)

    methods = []
    for sign in (_LT, _EQ, _GT):
        ids = [
            sign["id"] if position == index else _comparison_term(item)["id"]
            for position, item in enumerate(descriptors)
        ]
        methods.append(_global(_CHAIN_NAME[tuple(ids)]))
    return _app(
        "Order.comparison.rec0", _lambda(_CMP, chain_at), *methods,
        _comparison_term(descriptors[index]),
    )


def _int_compare_chain():
    def claim(a, b, c):
        return _chain(_app("Int.compare", a, b), _app("Int.compare", b, c),
                      _app("Int.compare", a, c))

    def c_recursor(sa, sb, a_term, b_term, x, y):
        return _lambda(_INT, lambda cc: _app(
            "Int.rec0", _lambda(_INT, lambda ccc: claim(a_term, b_term, ccc)),
            _lambda(_MAGNITUDE, lambda z: _int_chain_leaf(sa, sb, _NONNEG, x, y, z)),
            _lambda(_MAGNITUDE, lambda z: _int_chain_leaf(sa, sb, _NEG, x, y, z)),
            cc,
        ))

    def b_recursor(sa, a_term, x):
        return _lambda(_INT, lambda bb: _app(
            "Int.rec0",
            _lambda(_INT, lambda bbb: _pi(_INT, lambda cc: claim(a_term, bbb, cc))),
            _lambda(_MAGNITUDE, lambda y: c_recursor(sa, _NONNEG, a_term, _nonneg(y), x, y)),
            _lambda(_MAGNITUDE, lambda y: c_recursor(sa, _NEG, a_term, _neg_succ(y), x, y)),
            bb,
        ))

    def a_recursor():
        return _lambda(_INT, lambda aa: _app(
            "Int.rec0",
            _lambda(_INT, lambda aaa: _pi(_INT, lambda bb: _pi(
                _INT, lambda cc: claim(aaa, bb, cc),
            ))),
            _lambda(_MAGNITUDE, lambda x: b_recursor(_NONNEG, _nonneg(x), x)),
            _lambda(_MAGNITUDE, lambda x: b_recursor(_NEG, _neg_succ(x), x)),
            aa,
        ))

    return _theorem(
        "Int.compareChain",
        _nested(_pi, [_INT] * 3, claim),
        _nested(_lambda, [_INT] * 3, lambda a, b, c: _app(a_recursor(), a, b, c)),
    )


def _int_mixed_trans(identifier, kinds):
    first_accept, second_accept, goal_accept = (_accept_for(kind) for kind in kinds)

    def claim(a, b, c):
        return _arrow(
            first_accept(_app("Int.compare", a, b)),
            _arrow(second_accept(_app("Int.compare", b, c)),
                   goal_accept(_app("Int.compare", a, c))),
        )

    def proof(a, b, c):
        p = _app("Int.compare", a, b)
        q = _app("Int.compare", b, c)
        r = _app("Int.compare", a, c)
        chain = _app("Int.compareChain", a, b, c)
        return _lambda(first_accept(p), lambda first: _lambda(
            second_accept(q), lambda second: _app(
                _chain_accept_term_as(kinds, p, q, r, chain),
                first, second,
            ),
        ))

    return _theorem(
        identifier,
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


def _chain_accept_law(identifier, kinds):
    """Abstract chain projection: a 13-corner accept law for one mixture."""

    first_accept, second_accept, goal_accept = (_accept_for(kind) for kind in kinds)

    def claim(p, q, r):
        return _arrow(first_accept(p), _arrow(second_accept(q), goal_accept(r)))

    def proof(p, q, r):
        return _lambda(_chain(p, q, r), lambda value: _chain_accept_term_as(
            kinds, p, q, r, value,
        ))

    return _theorem(
        identifier,
        _nested(_pi, [_CMP] * 3, lambda p, q, r: _pi(
            _chain(p, q, r), lambda _: claim(p, q, r),
        )),
        _nested(_lambda, [_CMP] * 3, proof),
    )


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
                                      _app("Magnitude.compareChain", x, y, z)),
                first, second,
            ),
        ))

    return _theorem(
        identifier,
        _nested(_pi, [_MAGNITUDE] * 3, claim),
        _nested(_lambda, [_MAGNITUDE] * 3, proof),
    )


def _le_trans():
    """``le a b -> le b c -> le a c`` by the eight Int sign shapes.

    Only the all-nonnegative and all-negative corners need the magnitude
    chain law; every mixed corner is decided by the fixed signs, so the
    integer target stays under the checker's work budget.
    """

    def claim(a, b, c):
        return _arrow(
            _app("Int.le", a, b),
            _arrow(_app("Int.le", b, c), _app("Int.le", a, c)),
        )

    def leaf(sa, sb, sc, a_term, b_term, c_term, x, y, z):
        first_type = _app("Int.le", a_term, b_term)
        second_type = _app("Int.le", b_term, c_term)
        goal = _app("Int.le", a_term, c_term)
        if sa == "nonneg" and sb == "nonneg":
            if sc == "nonneg":
                return _lambda(first_type, lambda first: _lambda(
                    second_type, lambda second: _app(
                        "Order.chainAcceptLe",
                        _magnitude_compare(x, y), _magnitude_compare(y, z),
                        _magnitude_compare(x, z),
                        _app("Magnitude.compareChain", x, y, z),
                        first, second,
                    ),
                ))
            # A nonnegative is never le a negative: hypothesis and goal empty.
            return _lambda(first_type, lambda _: _lambda(
                second_type, lambda bad: bad,
            ))
        if sa == "nonneg" and sb == "neg":
            if sc == "neg":
                return _lambda(first_type, lambda bad: _lambda(
                    second_type, lambda _: bad,
                ))
            return _lambda(first_type, lambda bad: _lambda(
                second_type, lambda _: _absurd(goal, bad),
            ))
        if sa == "neg" and sb == "nonneg":
            if sc == "nonneg":
                # negative < nonnegative is decided; the goal is ``le`` of it.
                return _lambda(first_type, lambda _: _lambda(
                    second_type, lambda _: _TT,
                ))
            # A nonnegative is never le a negative: the second premise is empty.
            return _lambda(first_type, lambda _: _lambda(
                second_type, lambda bad: _absurd(goal, bad),
            ))
        if sb == "nonneg":
            # negative < nonnegative is decided; the second premise is empty.
            return _lambda(first_type, lambda _: _lambda(
                second_type, lambda bad: _absurd(goal, bad),
            ))
        if sc == "nonneg":
            return _lambda(first_type, lambda _: _lambda(
                second_type, lambda _: _TT,
            ))
        return _lambda(first_type, lambda first: _lambda(
            second_type, lambda second: _app(
                "Order.chainAcceptLe",
                _magnitude_compare(z, y), _magnitude_compare(y, x),
                _magnitude_compare(z, x),
                _app("Magnitude.compareChain", z, y, x),
                second, first,
            ),
        ))

    def c_methods(sa, sb, a_term, b_term, x, y):
        return (
            _lambda(_MAGNITUDE, lambda z: leaf(sa, sb, "nonneg", a_term, b_term, _nonneg(z), x, y, z)),
            _lambda(_MAGNITUDE, lambda z: leaf(sa, sb, "neg", a_term, b_term, _neg_succ(z), x, y, z)),
        )

    def c_recursor(sa, sb, a_term, b_term, x, y):
        nonneg_method, neg_method = c_methods(sa, sb, a_term, b_term, x, y)
        return _lambda(_INT, lambda cc: _app(
            "Int.rec0",
            _lambda(_INT, lambda ccc: claim(a_term, b_term, ccc)),
            nonneg_method, neg_method, cc,
        ))

    def b_methods(sa, a_term, x):
        return (
            _lambda(_MAGNITUDE, lambda y: c_recursor(sa, "nonneg", a_term, _nonneg(y), x, y)),
            _lambda(_MAGNITUDE, lambda y: c_recursor(sa, "neg", a_term, _neg_succ(y), x, y)),
        )

    def b_recursor(sa, a_term, x):
        nonneg_method, neg_method = b_methods(sa, a_term, x)
        return _lambda(_INT, lambda bb: _app(
            "Int.rec0",
            _lambda(_INT, lambda bbb: _pi(_INT, lambda cc: claim(a_term, bbb, cc))),
            nonneg_method, neg_method, bb,
        ))

    def a_methods():
        return (
            _lambda(_MAGNITUDE, lambda x: b_recursor("nonneg", _nonneg(x), x)),
            _lambda(_MAGNITUDE, lambda x: b_recursor("neg", _neg_succ(x), x)),
        )

    def recursor():
        nonneg_method, neg_method = a_methods()
        return _lambda(_INT, lambda aa: _app(
            "Int.rec0",
            _lambda(_INT, lambda aaa: _pi(_INT, lambda bb: _pi(
                _INT, lambda cc: claim(aaa, bb, cc),
            ))),
            nonneg_method, neg_method, aa,
        ))

    return _theorem(
        "le_trans",
        _nested(_pi, [_INT] * 3, claim),
        _nested(_lambda, [_INT] * 3, lambda a, b, c: _app(recursor(), a, b, c)),
    )


def _declarations():
    # The all-``le`` projection sits right after the chain inductive: the
    # archived ``le_trans`` rows only fit the work budget with that sharing
    # order.  The strict projection stays with its magnitude law.
    early = [_chain_accept_law("Order.chainAcceptLe", ("le", "le", "le"))]
    return [
        *_lex_declarations(prefix=early),
        _magnitude_compare_chain(),
        _chain_accept_law("Order.chainAcceptLt", ("lt", "lt", "lt")),
        _magnitude_lt_trans(),
        _magnitude_trans("Magnitude.leLtTrans", ("le", "lt", "lt")),
        _magnitude_trans("Magnitude.ltLeTrans", ("lt", "le", "lt")),
        _int_compare_chain(),
        _lt_trans(),
        _int_mixed_trans("le_lt_trans", ("le", "lt", "lt")),
        _int_mixed_trans("lt_le_trans", ("lt", "le", "lt")),
        _le_trans(),
    ]
