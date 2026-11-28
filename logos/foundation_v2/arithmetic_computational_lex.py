"""Conditional lexicographic transitivity for the computational comparator.

``Order.chain p q r`` records the comparison triples a total order admits:
either the middle and result signs are forced by the first two, or the first
two have opposite signs and the third is free. The kernel of this module is
``Order.lexChain``: a chain in the high component and a chain in the low
component induce a chain in the lexicographic product, so the three products
are related through ``Order.lex`` rather than through three unrelated tags.

``Positive.compareMoreMoreChain`` instantiates that kernel at the one-step
``more``/``more`` unfold: it relates ``compare a b``, ``compare b c`` and
``compare a c`` for a triple of constructed positives, given the chain of the
high parts and the chain of the low digits. It is conditional by design. The
digit chain itself is not proved here: the direct triple-table encoding was
metered past the frozen 250,000 work budget (artifact ``compare-chain-digit``
in the review notes), so the remaining rung stays open rather than assumed.

Measured with the frozen checker (SHA-256 ``9a6f0cd7…``): ``Order.lexChain``
and ``Positive.compareMoreMoreChain`` replay under ``--strict`` with an empty
assumption list. Neither is wired into ``_logic_order_declarations``.
"""

from .arithmetic import _app, _arrow, _inductive, _lambda, _pi, _theorem
from .arithmetic_compact import _DIGIT, _POSITIVE, _digit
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


def _chain(p, q, r):
    return _app("Order.chain", p, q, r)


def _lex(p, q):
    return _app("Order.lex", p, q)


def _product_constructor(p, q, r, low_p, low_q, low_r):
    def choose(high, low):
        if high["id"] == "Order.less":
            return _LT
        if high["id"] == "Order.greater":
            return _GT
        return low

    key = (
        choose(p, low_p)["id"],
        choose(q, low_q)["id"],
        choose(r, low_r)["id"],
    )
    return _app(_CHAIN_NAME[key])


def _chain_inductive():
    return _inductive(
        "Order.chain",
        [(f"Order.chain.{name}", (), triple) for name, triple in _CHAIN_TRIPLES],
        indices=(_CMP, _CMP, _CMP), eliminators=(0,),
    )


def _lex_chain():
    """chain p q r -> chain l1 l2 l3 -> chain (lex p l1) (lex q l2) (lex r l3)."""

    def claim(p, q, r):
        return _pi(_CMP, lambda l1: _pi(_CMP, lambda l2: _pi(_CMP, lambda l3: _arrow(
            _chain(l1, l2, l3),
            _chain(_lex(p, l1), _lex(q, l2), _lex(r, l3)),
        ))))

    def low_body(p, q, r, low_1, low_2, low_3, low):
        motive = _lambda(_CMP, lambda l1: _lambda(_CMP, lambda l2: _lambda(_CMP, lambda l3:
            _lambda(_chain(l1, l2, l3), lambda _: _chain(
                _lex(p, l1), _lex(q, l2), _lex(r, l3))))))
        methods = [
            _product_constructor(p, q, r, l1, l2, l3)
            for _, (l1, l2, l3) in _CHAIN_TRIPLES
        ]
        return _app("Order.chain.rec0", motive, *methods, low_1, low_2, low_3, low)

    def high_method(p, q, r):
        return _lambda(_CMP, lambda l1: _lambda(_CMP, lambda l2: _lambda(_CMP, lambda l3:
            _lambda(_chain(l1, l2, l3), lambda low: low_body(p, q, r, l1, l2, l3, low)))))

    def proof(p, q, r, high):
        motive = _lambda(_CMP, lambda pp: _lambda(_CMP, lambda qq: _lambda(_CMP, lambda rr:
            _lambda(_chain(pp, qq, rr), lambda _: claim(pp, qq, rr)))))
        methods = [high_method(p, q, r) for _, (p, q, r) in _CHAIN_TRIPLES]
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


def _declarations():
    return [
        _chain_inductive(),
        _lex_chain(),
        _more_more_chain(),
    ]
