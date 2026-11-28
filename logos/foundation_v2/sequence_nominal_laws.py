"""Sorted sequence bounds using the isolated nominal order provider."""

from .arithmetic import _INT, _app, _arrow, _int_literal, _lambda, _pi, _theorem
from .arithmetic_order_nominal import _le, _lt
from .sequence import _SEQ


def _sorted_cut(*, upper):
    def bind(make, continuation):
        return make(_SEQ, lambda xs: make(_INT, lambda i: make(
            _INT, lambda j: make(_INT, lambda target: continuation(xs, i, j, target)),
        )))

    def parts(xs, i, j, target):
        left, right = _app("Seq.nth", xs, i), _app("Seq.nth", xs, j)
        domains = (
            _app("Seq.sorted", xs), _le(_int_literal(0), i), _le(i, j),
            _lt(j, _app("Seq.len", xs)),
            _lt(target, left) if upper else _lt(right, target),
        )
        result = _lt(target, right) if upper else _lt(left, target)
        return left, right, domains, result

    def claim(xs, i, j, target):
        _, _, domains, result = parts(xs, i, j, target)
        for domain in reversed(domains):
            result = _arrow(domain, result)
        return result

    def proof(xs, i, j, target):
        left, right, domains, _ = parts(xs, i, j, target)
        ordered, nonnegative, index_order, bounded, cut = domains

        def use(s, nn, ij, bd, side):
            in_order = _app("sorted_elim", xs, i, j, s, nn, ij, bd)
            if upper:
                return _app("lt_le_trans", target, left, right, side, in_order)
            return _app("le_lt_trans", left, right, target, in_order, side)

        return _lambda(ordered, lambda s: _lambda(nonnegative, lambda nn: _lambda(
            index_order, lambda ij: _lambda(
                bounded, lambda bd: _lambda(cut, lambda side: use(s, nn, ij, bd, side)),
            ),
        )))

    return _theorem(
        "sorted_upper" if upper else "sorted_lower", bind(_pi, claim), bind(_lambda, proof),
    )


def _nominal_sorted_declarations():
    return [_sorted_cut(upper=False), _sorted_cut(upper=True)]
