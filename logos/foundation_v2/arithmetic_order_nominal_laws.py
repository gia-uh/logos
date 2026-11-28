"""Checked linear order clauses for the isolated nominal provider."""

from .arithmetic import _INT, _app, _arrow, _lambda, _pi, _theorem
from .arithmetic_order_nominal import _le, _lt, _next


def _cases(relation, a, b, witness, motive, left, right):
    return _app(
        relation + ".rec0",
        _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
            _app(relation, x, y), lambda _: motive(x, y),
        ))),
        left, right, a, b, witness,
    )


def _transitivity(name, first, second, conclusion, body):
    def bind(make, continuation):
        return make(_INT, lambda a: make(_INT, lambda b: make(_INT, lambda c: continuation(a, b, c))))

    def proof(a, b, c):
        return _lambda(first(a, b), lambda ab: _lambda(
            second(b, c), lambda bc: body(a, b, c, ab, bc),
        ))

    return _theorem(
        name,
        bind(_pi, lambda a, b, c: _arrow(first(a, b), _arrow(second(b, c), conclusion(a, c)))),
        bind(_lambda, proof),
    )


def _lt_trans():
    def method(a, b, c, ab, bc):
        def motive(lo, hi):
            return _pi(_INT, lambda d: _arrow(_lt(hi, d), _lt(lo, d)))

        def next_case(lo):
            return _lambda(_INT, lambda d: _app("Int.lt.prepend", lo, d))

        def more_case(lo, hi):
            return _lambda(_lt(_next(lo), hi), lambda _: _lambda(
                motive(_next(lo), hi), lambda ih: _lambda(_INT, lambda d: _lambda(
                    _lt(hi, d), lambda proof: _app("Int.lt.prepend", lo, d, _app(ih, d, proof)),
                )),
            ))

        return _app(_cases(
            "Int.lt", a, b, ab, motive,
            _lambda(_INT, next_case), _lambda(_INT, lambda lo: _lambda(_INT, lambda hi: more_case(lo, hi))),
        ), c, bc)

    return _transitivity("lt_trans", _lt, _lt, _lt, method)


def _le_lt_trans():
    def method(a, b, c, ab, bc):
        def motive(lo, hi):
            return _pi(_INT, lambda d: _arrow(_lt(hi, d), _lt(lo, d)))

        return _app(_cases(
            "Int.le", a, b, ab, motive,
            _lambda(_INT, lambda x: _lambda(_INT, lambda d: _lambda(_lt(x, d), lambda proof: proof))),
            _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
                _lt(x, y), lambda proof: _lambda(_INT, lambda d: _app("lt_trans", x, y, d, proof)),
            ))),
        ), c, bc)

    return _transitivity("le_lt_trans", _le, _lt, _lt, method)


def _lt_le_trans():
    def method(a, b, c, ab, bc):
        def motive(lo, hi):
            return _pi(_INT, lambda d: _arrow(_lt(d, lo), _lt(d, hi)))

        return _app(_cases(
            "Int.le", b, c, bc, motive,
            _lambda(_INT, lambda x: _lambda(_INT, lambda d: _lambda(_lt(d, x), lambda proof: proof))),
            _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
                _lt(x, y), lambda proof: _lambda(_INT, lambda d: _lambda(
                    _lt(d, x), lambda before: _app("lt_trans", d, x, y, before, proof),
                )),
            ))),
        ), a, ab)

    return _transitivity("lt_le_trans", _lt, _le, _lt, method)


def _le_trans():
    def method(a, b, c, ab, bc):
        def motive(lo, hi):
            return _pi(_INT, lambda d: _arrow(_le(hi, d), _le(lo, d)))

        return _app(_cases(
            "Int.le", a, b, ab, motive,
            _lambda(_INT, lambda x: _lambda(_INT, lambda d: _lambda(_le(x, d), lambda proof: proof))),
            _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
                _lt(x, y), lambda proof: _lambda(_INT, lambda d: _lambda(
                    _le(y, d), lambda after: _app(
                        "Int.le.strict", x, d, _app("lt_le_trans", x, y, d, proof, after),
                    ),
                )),
            ))),
        ), c, bc)

    return _transitivity("le_trans", _le, _le, _le, method)


def _nominal_linear_declarations():
    return [_lt_trans(), _le_lt_trans(), _lt_le_trans(), _le_trans()]
