"""Conditional lexicographic transitivity for the computational comparator.

``Order.chain p q r`` records the comparison triples a total order admits:
either the middle and result signs are forced by the first two, or the first
two have opposite signs and the third is free. ``Order.lexChain`` composes a
chain in the high component with a chain in the low component into a chain of
the lexicographic products, and ``Order.chainCongr`` transports a chain across
three equalities of arbitrary comparison values. ``Positive.compareMoreMoreChain``
instantiates the kernel at the one-step ``more``/``more`` unfold, so
``compare a b``, ``compare b c`` and ``compare a c`` are related for the same
triple.

``Digit.compareChain`` reaches the digit rung without a 512-way table. Each
radix-8 digit is projected to three ``Order.bit`` values, the two-argument
equation against the production ``Digit.compare`` is certified once over 8×8
cases (``Digit.compareEqBits``), and boolean comparison transitivity takes the
eight triples ``Order.bit.compareChain``. ``Order.bitsCompareChain`` then
composes the three bit chains twice through ``Order.lexChain``.

``Positive.compareEqStep`` states the exact one-step equation
``compare p q = lex (Magnitude.compare (high p) (high q))
(Digit.compare (low p) (low q))`` with ``q`` generic; the folded induction
returns it by conversion. ``Magnitude.compareChainZero`` and
``Magnitude.compareChainPositive`` lift the high part across the zero/positive
shapes in four leaves each, and the second takes the positive chain as its
only hypothesis. They are the pieces of the positive rung, but the rung is measured far past
the budget: on the frozen diagnostic profile the declaration prefix already
costs 553,362 work units and ``Positive.compareChain`` itself 666,717 (total
1,396,281 against 250,000), after ``Positive.chainOf`` had already cut the
final term from 1,553,985. The induction is not merely sharing a budget with
the digit proof; it is the dominant cost. The source is preserved here and the
declaration is not registered.

Measured with the frozen checker (SHA-256 ``9a6f0cd7…``): every theorem here
replays under ``--strict`` with an empty assumption list, and the whole
``Digit.compareChain`` dependency artifact stays under 250,000 work units.
Nothing is wired into ``_logic_order_declarations``.
"""

from .arithmetic import _app, _arrow, _definition, _global, _inductive, _lambda, _pi, _theorem
from .arithmetic_compact import (
    _DIGIT, _MAGNITUDE, _POSITIVE, _digit, _positive_induct, _positive_literal,
)
from .arithmetic_induction import _eq, _refl, _transport
from .arithmetic_order import _CMP, _EQ, _GT, _LT

_CHAIN_TRIPLES = (
    ("ltLt", (_LT, _LT, _LT)),
    ("ltEq", (_LT, _EQ, _LT)),
    ("eqLt", (_EQ, _LT, _LT)),
    ("eqEq", (_EQ, _EQ, _EQ)),
    ("gtGt", (_GT, _GT, _GT)),
    ("gtEq", (_GT, _EQ, _GT)),
    ("eqGt", (_EQ, _GT, _GT)),
    ("ltGtLt", (_LT, _GT, _LT)),
    ("ltGtEq", (_LT, _GT, _EQ)),
    ("ltGtGt", (_LT, _GT, _GT)),
    ("gtLtLt", (_GT, _LT, _LT)),
    ("gtLtEq", (_GT, _LT, _EQ)),
    ("gtLtGt", (_GT, _LT, _GT)),
)

_CHAIN_NAME = {
    (left["id"], middle["id"], right["id"]): f"Order.chain.{name}"
    for name, (left, middle, right) in _CHAIN_TRIPLES
}

_BIT = _global("Order.bit")
_BIT_FALSE = _global("Order.bit.false")
_BIT_TRUE = _global("Order.bit.true")
_BITS = (_BIT_FALSE, _BIT_TRUE)
_CMP_OF = {"lt": _LT, "eq": _EQ, "gt": _GT}


def _nested(builder, domains, body):
    def build(position, arguments):
        if position == len(domains):
            return body(*arguments)
        return builder(domains[position], lambda bound: build(position + 1, arguments + [bound]))

    return build(0, [])


def _chain(p, q, r):
    return _app("Order.chain", p, q, r)


def _lex(p, q):
    return _app("Order.lex", p, q)


def _sign(x, y):
    return "lt" if x < y else ("gt" if x > y else "eq")


def _name(left, middle, right):
    return _app(_CHAIN_NAME[(left["id"], middle["id"], right["id"])])


def _chain_inductive():
    return _inductive(
        "Order.chain",
        [(f"Order.chain.{name}", (), triple) for name, triple in _CHAIN_TRIPLES],
        indices=(_CMP, _CMP, _CMP), eliminators=(0,),
    )


def _chain_swap():
    """chain p q r -> chain q p r: the first two comparisons commute.

    Both orders are admitted triples, so every corner maps to the constructor
    with the first two indices exchanged.  The chain proof itself has no
    fields to move.
    """

    def claim(p, q, r):
        return _chain(q, p, r)

    def method(p0, q0, r0):
        swapped = _CHAIN_NAME[(q0["id"], p0["id"], r0["id"])]
        return _global(swapped)

    motive = _lambda(_CMP, lambda pp: _lambda(_CMP, lambda qq: _lambda(_CMP, lambda rr:
        _lambda(_chain(pp, qq, rr), lambda _: claim(pp, qq, rr)))))
    methods = [method(p0, q0, r0) for _, (p0, q0, r0) in _CHAIN_TRIPLES]
    return _theorem(
        "Order.chainSwap",
        _nested(_pi, [_CMP] * 3, lambda p, q, r: _arrow(
            _chain(p, q, r), _chain(q, p, r),
        )),
        _nested(_lambda, [_CMP] * 3, lambda p, q, r: _lambda(
            _chain(p, q, r),
            lambda value: _app("Order.chain.rec0", motive, *methods, p, q, r, value),
        )),
    )


def _lex_chain():
    """chain p q r -> chain l1 l2 l3 -> chain (lex p l1) (lex q l2) (lex r l3).

    Only the two-equal case reads the low chain. When a high comparison is
    decided, the product is decided too, so the low chain is not unfolded.
    """

    def claim(p, q, r):
        return _pi(_CMP, lambda l1: _pi(_CMP, lambda l2: _pi(_CMP, lambda l3: _arrow(
            _chain(l1, l2, l3),
            _chain(_lex(p, l1), _lex(q, l2), _lex(r, l3)),
        ))))

    def side(p, q, r, low_1, low_2, low_3, low):
        if q["id"] != "Order.equal":
            if p["id"] != "Order.equal":
                if r["id"] != "Order.equal":
                    return _name(p, q, r)
                motive = _lambda(_CMP, lambda x: _chain(p, q, x))
                return _app("Order.comparison.rec0", motive,
                            *[_name(p, q, x) for x in (_LT, _EQ, _GT)], low_3)
            # p equal, q decided: the result follows q, and only the first low value is free
            motive = _lambda(_CMP, lambda x: _chain(x, q, q))
            return _app("Order.comparison.rec0", motive,
                        *[_name(x, q, q) for x in (_LT, _EQ, _GT)], low_1)
        if p["id"] == "Order.equal":
            return low
        # q equal, p decided: only the middle low value is free
        motive = _lambda(_CMP, lambda x: _chain(p, x, p))
        return _app("Order.comparison.rec0", motive,
                    *[_name(p, x, p) for x in (_LT, _EQ, _GT)], low_2)

    def high_method(p, q, r):
        return _lambda(_CMP, lambda l1: _lambda(_CMP, lambda l2: _lambda(_CMP, lambda l3:
            _lambda(_chain(l1, l2, l3), lambda low: side(p, q, r, l1, l2, l3, low)))))

    def proof(p, q, r, high):
        motive = _lambda(_CMP, lambda pp: _lambda(_CMP, lambda qq: _lambda(_CMP, lambda rr:
            _lambda(_chain(pp, qq, rr), lambda _: claim(pp, qq, rr)))))
        methods = [high_method(p0, q0, r0) for _, (p0, q0, r0) in _CHAIN_TRIPLES]
        return _app("Order.chain.rec0", motive, *methods, p, q, r, high)

    return _theorem(
        "Order.lexChain",
        _pi(_CMP, lambda p: _pi(_CMP, lambda q: _pi(_CMP, lambda r: _arrow(
            _chain(p, q, r), claim(p, q, r))))),
        _lambda(_CMP, lambda p: _lambda(_CMP, lambda q: _lambda(_CMP, lambda r:
            _lambda(_chain(p, q, r), lambda high: proof(p, q, r, high))))),
    )


def _compare(a, b):
    return _app("Positive.compare", a, b)


def _digit_compare(a, b):
    return _app("Digit.compare", a, b)


def _more(low, high):
    return _app("Positive.more", low, high)


def _magnitude_compare(a, b):
    return _app("Magnitude.compare", a, b)


def _magnitude_literal(value):
    from .arithmetic_compact import _magnitude_literal as literal

    return literal(value)


def _positive(value):
    return _app("Magnitude.positive", value)


def _high(p):
    return _app("Positive.high", p)


def _low(p):
    return _app("Positive.low", p)


def _more_more_chain():
    """Relate compare(a,b), compare(b,c), compare(a,c) for constructed positives."""

    def claim(lo, hi, lb, hb, lc, hc):
        return _arrow(
            _chain(_compare(hi, hb), _compare(hb, hc), _compare(hi, hc)),
            _arrow(
                _chain(_digit_compare(lo, lb), _digit_compare(lb, lc), _digit_compare(lo, lc)),
                _chain(
                    _compare(_more(lo, hi), _more(lb, hb)),
                    _compare(_more(lb, hb), _more(lc, hc)),
                    _compare(_more(lo, hi), _more(lc, hc)),
                ),
            ),
        )

    def proof(lo, hi, lb, hb, lc, hc):
        return _lambda(
            _chain(_compare(hi, hb), _compare(hb, hc), _compare(hi, hc)),
            lambda high: _lambda(
                _chain(_digit_compare(lo, lb), _digit_compare(lb, lc), _digit_compare(lo, lc)),
                lambda low: _app(
                    "Order.lexChain",
                    _compare(hi, hb), _compare(hb, hc), _compare(hi, hc), high,
                    _digit_compare(lo, lb), _digit_compare(lb, lc), _digit_compare(lo, lc), low,
                ),
            ),
        )

    return _theorem(
        "Positive.compareMoreMoreChain",
        _pi(_DIGIT, lambda lo: _pi(_POSITIVE, lambda hi: _pi(_DIGIT, lambda lb: _pi(
            _POSITIVE, lambda hb: _pi(_DIGIT, lambda lc: _pi(_POSITIVE, lambda hc:
                claim(lo, hi, lb, hb, lc, hc))))))),
        _lambda(_DIGIT, lambda lo: _lambda(_POSITIVE, lambda hi: _lambda(_DIGIT, lambda lb: _lambda(
            _POSITIVE, lambda hb: _lambda(_DIGIT, lambda lc: _lambda(_POSITIVE, lambda hc:
                proof(lo, hi, lb, hb, lc, hc))))))),
    )


def _bit_inductive():
    return _inductive(
        "Order.bit",
        [("Order.bit.false", (), ()), ("Order.bit.true", (), ())],
        eliminators=(0,),
    )


def _bit_cases(result, on_false, on_true, value):
    return _app("Order.bit.rec0", _lambda(_BIT, lambda _: result), on_false, on_true, value)


def _bit_elim(motive, on_false, on_true, value):
    return _app("Order.bit.rec0", _lambda(_BIT, motive), on_false, on_true, value)


def _bit_compare(a, b):
    return _app("Order.bit.compare", a, b)


def _bit_compare_definition():
    body = _lambda(_BIT, lambda a: _lambda(_BIT, lambda b: _bit_cases(
        _CMP, _bit_cases(_CMP, _EQ, _LT, b), _bit_cases(_CMP, _GT, _EQ, b), a)))
    return _definition("Order.bit.compare", _pi(_BIT, lambda a: _pi(_BIT, lambda b: _CMP)), body)


def _bit_chain():
    """Boolean comparison transitivity: the eight triples."""

    def ch(x, y, z):
        return _chain(_bit_compare(x, y), _bit_compare(y, z), _bit_compare(x, z))

    def leaf(a, b, c):
        return _name(_CMP_OF[_sign(a, b)], _CMP_OF[_sign(b, c)], _CMP_OF[_sign(a, c)])

    def case_z(a, b):
        return _lambda(_BIT, lambda z: _bit_elim(
            lambda zz: ch(_BITS[a], _BITS[b], zz),
            *[leaf(a, b, c) for c in (0, 1)], z))

    def case_y(a):
        return _lambda(_BIT, lambda y: _bit_elim(
            lambda yy: _pi(_BIT, lambda z: ch(_BITS[a], yy, z)),
            *[case_z(a, b) for b in (0, 1)], y))

    motive = lambda x: _pi(_BIT, lambda y: _pi(_BIT, lambda z: ch(x, y, z)))
    return _theorem(
        "Order.bit.compareChain",
        _pi(_BIT, motive),
        _lambda(_BIT, lambda x: _bit_elim(motive, *[case_y(a) for a in (0, 1)], x)),
    )


def _bit_projection(name, shift):
    return _definition(
        name, _arrow(_DIGIT, _BIT),
        _lambda(_DIGIT, lambda d: _app(
            "Digit.rec0", _lambda(_DIGIT, lambda _: _BIT),
            *[_BITS[(value >> shift) & 1] for value in range(8)], d)),
    )


def _bits_compare(a2, a1, a0, b2, b1, b0):
    return _app("Order.bitsCompare", a2, a1, a0, b2, b1, b0)


def _bits_compare_definition():
    def term(b2, b1, b0, c2, c1, c0):
        return _lex(_bit_compare(b2, c2), _lex(_bit_compare(b1, c1), _bit_compare(b0, c0)))

    domains = [_BIT] * 6
    return _definition(
        "Order.bitsCompare",
        _nested(_pi, domains, lambda *_: _CMP),
        _nested(_lambda, domains, term),
    )


def _bits_chain():
    """The three bit chains compose through ``Order.lexChain`` twice."""

    def claim(x2, x1, x0, y2, y1, y0, z2, z1, z0):
        return _chain(
            _bits_compare(x2, x1, x0, y2, y1, y0),
            _bits_compare(y2, y1, y0, z2, z1, z0),
            _bits_compare(x2, x1, x0, z2, z1, z0),
        )

    def proof(x2, x1, x0, y2, y1, y0, z2, z1, z0):
        pair = _app(
            "Order.lexChain",
            _bit_compare(x1, y1), _bit_compare(y1, z1), _bit_compare(x1, z1),
            _app("Order.bit.compareChain", x1, y1, z1),
            _bit_compare(x0, y0), _bit_compare(y0, z0), _bit_compare(x0, z0),
            _app("Order.bit.compareChain", x0, y0, z0),
        )
        return _app(
            "Order.lexChain",
            _bit_compare(x2, y2), _bit_compare(y2, z2), _bit_compare(x2, z2),
            _app("Order.bit.compareChain", x2, y2, z2),
            _lex(_bit_compare(x1, y1), _bit_compare(x0, y0)),
            _lex(_bit_compare(y1, z1), _bit_compare(y0, z0)),
            _lex(_bit_compare(x1, z1), _bit_compare(x0, z0)),
            pair,
        )

    domains = [_BIT] * 9
    return _theorem(
        "Order.bitsCompareChain",
        _nested(_pi, domains, claim),
        _nested(_lambda, domains, proof),
    )


def _symm(a, b, path):
    return _app(
        "logic.Eq.0.elim.0", _CMP, a,
        _lambda(_CMP, lambda x: _lambda(_eq(_CMP, a, x), lambda _: _eq(_CMP, x, a))),
        _refl(_CMP, a), b, path,
    )


def _chain_congruence():
    """Transport a chain across three equalities of arbitrary comparisons."""

    def claim(p, pp, q, qq, r, rr):
        return _arrow(
            _eq(_CMP, p, pp),
            _arrow(_eq(_CMP, q, qq), _arrow(
                _eq(_CMP, r, rr), _arrow(_chain(p, q, r), _chain(pp, qq, rr)))),
        )

    def proof(p, pp, q, qq, r, rr):
        return _lambda(_eq(_CMP, p, pp), lambda first: _lambda(_eq(_CMP, q, qq), lambda second:
            _lambda(_eq(_CMP, r, rr), lambda third: _lambda(_chain(p, q, r), lambda value:
                _transport(
                    _CMP, r, rr, third, lambda x: _chain(pp, qq, x),
                    _transport(
                        _CMP, q, qq, second, lambda x: _chain(pp, x, r),
                        _transport(_CMP, p, pp, first, lambda x: _chain(x, q, r), value),
                    ),
                )))))

    return _theorem(
        "Order.chainCongr",
        _nested(_pi, [_CMP] * 6, claim),
        _nested(_lambda, [_CMP] * 6, proof),
    )


def _digit_compare_eq_bits():
    """``Digit.compare`` equals the three-bit comparison, once over 8×8 cases."""

    def lhs(x, y):
        return _digit_compare(x, y)

    def rhs(x, y):
        return _bits_compare(
            _app("Order.digitBit2", x), _app("Order.digitBit1", x), _app("Order.digitBit0", x),
            _app("Order.digitBit2", y), _app("Order.digitBit1", y), _app("Order.digitBit0", y),
        )

    def claim(x, y):
        return _eq(_CMP, lhs(x, y), rhs(x, y))

    def case_y(a):
        return _lambda(_DIGIT, lambda y: _app(
            "Digit.rec0", _lambda(_DIGIT, lambda yy: claim(_digit(a), yy)),
            *[_refl(_CMP, _CMP_OF[_sign(a, b)]) for b in range(8)], y))

    return _theorem(
        "Digit.compareEqBits",
        _pi(_DIGIT, lambda x: _pi(_DIGIT, lambda y: claim(x, y))),
        _lambda(_DIGIT, lambda x: _app(
            "Digit.rec0", _lambda(_DIGIT, lambda xx: _pi(_DIGIT, lambda y: claim(xx, y))),
            *[case_y(a) for a in range(8)], x)),
    )


def _digit_chain():
    """Digit comparison transitivity, transported from the bit chain."""

    def d(x, y):
        return _digit_compare(x, y)

    def bits(x, y):
        return _bits_compare(
            _app("Order.digitBit2", x), _app("Order.digitBit1", x), _app("Order.digitBit0", x),
            _app("Order.digitBit2", y), _app("Order.digitBit1", y), _app("Order.digitBit0", y),
        )

    def claim(x, y, z):
        return _chain(d(x, y), d(y, z), d(x, z))

    def proof(x, y, z):
        value = _app(
            "Order.bitsCompareChain",
            _app("Order.digitBit2", x), _app("Order.digitBit1", x), _app("Order.digitBit0", x),
            _app("Order.digitBit2", y), _app("Order.digitBit1", y), _app("Order.digitBit0", y),
            _app("Order.digitBit2", z), _app("Order.digitBit1", z), _app("Order.digitBit0", z),
        )
        return _app(
            "Order.chainCongr",
            bits(x, y), d(x, y), bits(y, z), d(y, z), bits(x, z), d(x, z),
            _symm(d(x, y), bits(x, y), _app("Digit.compareEqBits", x, y)),
            _symm(d(y, z), bits(y, z), _app("Digit.compareEqBits", y, z)),
            _symm(d(x, z), bits(x, z), _app("Digit.compareEqBits", x, z)),
            value,
        )

    return _theorem(
        "Digit.compareChain",
        _nested(_pi, [_DIGIT] * 3, claim),
        _nested(_lambda, [_DIGIT] * 3, proof),
    )






_CHAIN_LT_TRIPLES = (
    ("ltLt", (_LT, _LT, _LT)),
    ("ltEq", (_LT, _EQ, _LT)),
    ("eqLt", (_EQ, _LT, _LT)),
    ("eqEq", (_EQ, _EQ, _EQ)),
)

_CHAIN_LT_NAME = {
    (left["id"], middle["id"], right["id"]): f"Order.chainLt.{name}"
    for name, (left, middle, right) in _CHAIN_LT_TRIPLES
}


def _chain_lt(p, q, r):
    return _app("Order.chainLt", p, q, r)


def _chain_lt_inductive():
    return _inductive(
        "Order.chainLt",
        [(f"Order.chainLt.{name}", (), triple) for name, triple in _CHAIN_LT_TRIPLES],
        indices=(_CMP, _CMP, _CMP), eliminators=(0,),
    )


def _lex_chain_lt():
    """chainLt p q r -> chainLt l1 l2 l3 -> chainLt (lex p l1) (lex q l2) (lex r l3).

    The strict-only fragment: four triples instead of the thirteen a total
    order admits. The two-equal high case passes the low chain through; the
    two mixed cases read it to recover the free low component.

    The hypothesis is sufficient, not necessary. A strict chain can be decided
    entirely by the high parts while the lows are not a ``chainLt``: decimal
    15 < 16 < 24 has radix-8 highs 1, 2, 3 and lows 7, 0, 0. A direct proof of
    the universal row must quantify the low comparisons freely whenever a
    strict high comparison decides the result, and use low transitivity only
    when all high parts tie. Do not wire this helper into the legacy
    ``lt_trans`` row as if its hypothesis were necessary.
    """

    def claim(p, q, r):
        return _pi(_CMP, lambda l1: _pi(_CMP, lambda l2: _pi(_CMP, lambda l3: _arrow(
            _chain_lt(l1, l2, l3),
            _chain_lt(_lex(p, l1), _lex(q, l2), _lex(r, l3)),
        ))))

    def side(p, q, r, low_1, low_2, low_3, low):
        if p["id"] != "Order.equal" and q["id"] != "Order.equal":
            return _app(_CHAIN_LT_NAME[(_LT["id"], _LT["id"], _LT["id"])])
        if p["id"] == "Order.equal" and q["id"] == "Order.equal":
            return low
        if p["id"] == "Order.equal":
            choice = {"ltLt": "ltLt", "ltEq": "ltLt", "eqLt": "eqLt", "eqEq": "eqLt"}
        else:
            choice = {"ltLt": "ltLt", "ltEq": "ltEq", "eqLt": "ltLt", "eqEq": "ltEq"}
        motive = _lambda(_CMP, lambda a: _lambda(_CMP, lambda b: _lambda(_CMP, lambda c:
            _lambda(_chain_lt(a, b, c), lambda _: _chain_lt(
                _lex(p, a), _lex(q, b), _lex(r, c))))))
        methods = [_app("Order.chainLt." + choice[name]) for name, _ in _CHAIN_LT_TRIPLES]
        return _app("Order.chainLt.rec0", motive, *methods, low_1, low_2, low_3, low)

    def high_method(p, q, r):
        return _lambda(_CMP, lambda l1: _lambda(_CMP, lambda l2: _lambda(_CMP, lambda l3:
            _lambda(_chain_lt(l1, l2, l3), lambda low: side(p, q, r, l1, l2, l3, low)))))

    def proof(p, q, r, high):
        motive = _lambda(_CMP, lambda pp: _lambda(_CMP, lambda qq: _lambda(_CMP, lambda rr:
            _lambda(_chain_lt(pp, qq, rr), lambda _: claim(pp, qq, rr)))))
        methods = [high_method(p, q, r) for _, (p, q, r) in _CHAIN_LT_TRIPLES]
        return _app("Order.chainLt.rec0", motive, *methods, p, q, r, high)

    return _theorem(
        "Order.lexChainLt",
        _pi(_CMP, lambda p: _pi(_CMP, lambda q: _pi(_CMP, lambda r: _arrow(
            _chain_lt(p, q, r), claim(p, q, r))))),
        _lambda(_CMP, lambda p: _lambda(_CMP, lambda q: _lambda(_CMP, lambda r:
            _lambda(_chain_lt(p, q, r), lambda high: proof(p, q, r, high))))),
    )


def _positive_step_equation():
    """The one-step comparison equation, with the second argument generic."""

    def claim(p, q):
        return _eq(_CMP, _compare(p, q), _lex(_magnitude_compare(_high(p), _high(q)),
                                              _digit_compare(_low(p), _low(q))))

    def last_case(d):
        return _lambda(_POSITIVE, lambda q: _refl(_CMP, _lex(
            _magnitude_compare(_high(_positive_literal(d)), _high(q)),
            _digit_compare(_low(_positive_literal(d)), _low(q)))))

    def more(la, ha, ih):
        return _lambda(_POSITIVE, lambda q: _refl(_CMP, _lex(
            _magnitude_compare(_high(_more(la, ha)), _high(q)),
            _digit_compare(_low(_more(la, ha)), _low(q)))))

    motive = lambda p: _pi(_POSITIVE, lambda q: claim(p, q))
    return _theorem(
        "Positive.compareEqStep",
        _pi(_POSITIVE, motive),
        _lambda(_POSITIVE, lambda p: _positive_induct(
            motive, [last_case(d) for d in range(1, 8)], more, p)),
    )


def _high_chain_zero():
    """chain (mag 0 y) (mag y z) (mag 0 z): four magnitude shapes."""

    def claim(y, z):
        return _chain(_magnitude_compare(_magnitude_literal(0), y), _magnitude_compare(y, z),
                      _magnitude_compare(_magnitude_literal(0), z))

    def zero_leaf(y_term, y_shape):
        return _name(_EQ, _EQ, _EQ) if y_shape == "zero" else _name(_LT, _GT, _EQ)

    def pos_leaf(y_term, y_shape, pz):
        if y_shape == "zero":
            return _name(_EQ, _LT, _LT)
        middle = _magnitude_compare(y_term, _positive(pz))
        return _app(
            "Order.comparison.rec0",
            _lambda(_CMP, lambda value: _chain(
                _magnitude_compare(_magnitude_literal(0), y_term), value,
                _magnitude_compare(_magnitude_literal(0), _positive(pz)))),
            _name(_LT, _LT, _LT), _name(_LT, _EQ, _LT), _name(_LT, _GT, _LT), middle,
        )

    def y_method(y_term, y_shape):
        def build(zvar):
            return _app(
                "Magnitude.rec0",
                _lambda(_MAGNITUDE, lambda z: claim(y_term, z)),
                zero_leaf(y_term, y_shape),
                _lambda(_POSITIVE, lambda pz: pos_leaf(y_term, y_shape, pz)), zvar,
            )
        return _lambda(_MAGNITUDE, build)

    motive = lambda y: _pi(_MAGNITUDE, lambda z: claim(y, z))
    return _theorem(
        "Magnitude.compareChainZero",
        _pi(_MAGNITUDE, motive),
        _lambda(_MAGNITUDE, lambda y: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, motive),
            y_method(_magnitude_literal(0), "zero"),
            _lambda(_POSITIVE, lambda py: y_method(_positive(py), "pos")), y)),
    )


def _high_chain_positive():
    """chain (mag (pos x) y) (mag y z) (mag (pos x) z), given the positive chain."""

    def claim(x, y, z):
        return _chain(_magnitude_compare(_positive(x), y), _magnitude_compare(y, z),
                      _magnitude_compare(_positive(x), z))

    def hyp_type(x):
        return _pi(_POSITIVE, lambda py: _pi(_POSITIVE, lambda pz:
            _chain(_compare(x, py), _compare(py, pz), _compare(x, pz))))

    def z_elim(x, y_term, y_shape, y_pos, zvar, h):
        def zero_leaf():
            if y_shape == "zero":
                return _name(_GT, _EQ, _GT)
            return _app(
                "Order.comparison.rec0",
                _lambda(_CMP, lambda value: _chain(
                    value, _magnitude_compare(y_term, _magnitude_literal(0)),
                    _magnitude_compare(_positive(x), _magnitude_literal(0)))),
                _name(_LT, _GT, _GT), _name(_EQ, _GT, _GT), _name(_GT, _GT, _GT),
                _magnitude_compare(_positive(x), y_term),
            )

        def pos_leaf(pz):
            if y_shape == "zero":
                return _app(
                    "Order.comparison.rec0",
                    _lambda(_CMP, lambda value: _chain(
                        _magnitude_compare(_positive(x), _magnitude_literal(0)),
                        _magnitude_compare(_magnitude_literal(0), _positive(pz)), value)),
                    _name(_GT, _LT, _LT), _name(_GT, _LT, _EQ), _name(_GT, _LT, _GT),
                    _magnitude_compare(_positive(x), _positive(pz)),
                )
            return _app(_app(h, y_pos), pz)

        return _app(
            "Magnitude.rec0",
            _lambda(_MAGNITUDE, lambda z: claim(x, y_term, z)),
            zero_leaf(), _lambda(_POSITIVE, pos_leaf), zvar,
        )

    def y_method(x, y_term, y_shape, y_pos):
        def build(zvar):
            return _lambda(hyp_type(x), lambda h: z_elim(x, y_term, y_shape, y_pos, zvar, h))
        return _lambda(_MAGNITUDE, build)

    return _theorem(
        "Magnitude.compareChainPositive",
        _pi(_POSITIVE, lambda x: _pi(_MAGNITUDE, lambda y: _pi(_MAGNITUDE, lambda z:
            _arrow(hyp_type(x), claim(x, y, z))))),
        _lambda(_POSITIVE, lambda x: _lambda(_MAGNITUDE, lambda y: _lambda(_MAGNITUDE, lambda z:
            _lambda(hyp_type(x), lambda h: _app(_app(_app("Magnitude.rec0",
                _lambda(_MAGNITUDE, lambda yy: _pi(_MAGNITUDE, lambda zz: _arrow(hyp_type(x), claim(x, yy, zz)))),
                y_method(x, _magnitude_literal(0), "zero", None),
                _lambda(_POSITIVE, lambda py: y_method(x, _positive(py), "pos", py)), y), z), h))))),
    )




def _positive_chain_of():
    """Compose a positive triple from the three comparison equations and chains.

    All the work that repeats in every induction case lives here once: the
    lexicographic chain on the two component chains and the transport of its
    three products to the three ``compare`` terms.
    """

    def claim(a, b, c, p, q, r, l1, l2, l3):
        return _arrow(
            _eq(_CMP, _compare(a, b), _lex(p, l1)),
            _arrow(
                _eq(_CMP, _compare(b, c), _lex(q, l2)),
                _arrow(
                    _eq(_CMP, _compare(a, c), _lex(r, l3)),
                    _arrow(_chain(p, q, r), _arrow(
                        _chain(l1, l2, l3), _chain(_compare(a, b), _compare(b, c), _compare(a, c)))),
                ),
            ),
        )

    def proof(a, b, c, p, q, r, l1, l2, l3):
        def body(first, second, third, high, low):
            value = _app("Order.lexChain", p, q, r, high, l1, l2, l3, low)
            return _app(
                "Order.chainCongr",
                _lex(p, l1), _compare(a, b), _lex(q, l2), _compare(b, c),
                _lex(r, l3), _compare(a, c),
                _symm(_compare(a, b), _lex(p, l1), first),
                _symm(_compare(b, c), _lex(q, l2), second),
                _symm(_compare(a, c), _lex(r, l3), third),
                value,
            )

        return _lambda(_eq(_CMP, _compare(a, b), _lex(p, l1)), lambda first: _lambda(
            _eq(_CMP, _compare(b, c), _lex(q, l2)), lambda second: _lambda(
                _eq(_CMP, _compare(a, c), _lex(r, l3)), lambda third: _lambda(
                    _chain(p, q, r), lambda high: _lambda(
                        _chain(l1, l2, l3), lambda low:
                            body(first, second, third, high, low))))))

    domains = [_POSITIVE, _POSITIVE, _POSITIVE] + [_CMP] * 6
    return _theorem(
        "Positive.chainOf",
        _nested(_pi, domains, claim),
        _nested(_lambda, domains, proof),
    )


def _positive_chain():
    """chain (compare a b) (compare b c) (compare a c), by induction on a."""

    def claim(a, b, c):
        return _chain(_compare(a, b), _compare(b, c), _compare(a, c))

    def compose(a, b, c, high, low):
        return _app(
            "Positive.chainOf", a, b, c,
            _magnitude_compare(_high(a), _high(b)),
            _magnitude_compare(_high(b), _high(c)),
            _magnitude_compare(_high(a), _high(c)),
            _digit_compare(_low(a), _low(b)),
            _digit_compare(_low(b), _low(c)),
            _digit_compare(_low(a), _low(c)),
            _app("Positive.compareEqStep", a, b),
            _app("Positive.compareEqStep", b, c),
            _app("Positive.compareEqStep", a, c),
            high, low,
        )

    def last_case(d):
        a = _positive_literal(d)
        def body(b):
            return _lambda(_POSITIVE, lambda c: compose(
                a, b, c,
                _app("Magnitude.compareChainZero", _high(b), _high(c)),
                _app("Digit.compareChain", _digit(d), _low(b), _low(c))))
        return _lambda(_POSITIVE, body)

    def more(la, ha, ih):
        a = _more(la, ha)
        def body(b):
            def inner(c):
                high = _app("Magnitude.compareChainPositive", ha, _high(b), _high(c),
                    _lambda(_POSITIVE, lambda py: _lambda(_POSITIVE, lambda pz:
                        _app(_app(ih, py), pz))))
                return compose(a, b, c, high,
                               _app("Digit.compareChain", la, _low(b), _low(c)))
            return _lambda(_POSITIVE, inner)
        return _lambda(_POSITIVE, body)

    motive = lambda a: _pi(_POSITIVE, lambda b: _pi(_POSITIVE, lambda c: claim(a, b, c)))
    return _theorem(
        "Positive.compareChain",
        _pi(_POSITIVE, motive),
        _lambda(_POSITIVE, lambda a: _positive_induct(
            motive, [last_case(d) for d in range(1, 8)], more, a)),
    )


def _declarations(prefix=()):
    """The chain kernel; ``prefix`` is checked right after the chain itself.

    The signed module places its generic accept laws there so an artifact that
    needs one pays for it before the large positive chain.
    """

    return [
        _chain_inductive(),
        *prefix,
        _chain_swap(),
        _lex_chain(),
        _chain_lt_inductive(),
        _lex_chain_lt(),
        _more_more_chain(),
        _bit_inductive(),
        _bit_compare_definition(),
        _bit_chain(),
        _bit_projection("Order.digitBit2", 2),
        _bit_projection("Order.digitBit1", 1),
        _bit_projection("Order.digitBit0", 0),
        _bits_compare_definition(),
        _bits_chain(),
        _chain_congruence(),
        _digit_compare_eq_bits(),
        _digit_chain(),
        _positive_step_equation(),
        _high_chain_zero(),
        _high_chain_positive(),
        _positive_chain_of(),
        _positive_chain(),
    ]
