"""Checked linear order clauses for the isolated nominal provider."""

from .arithmetic import _INT, _app, _arrow, _lambda, _pi, _theorem
from .arithmetic_order_nominal import _le, _lt, _next


def _cases(relation, a, b, witness, motive, left, right, *, sort=0):
    return _app(
        f"{relation}.rec{sort}",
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


def _order_introductions():
    return [
        _theorem(
            "le_refl", _pi(_INT, lambda a: _le(a, a)), _app("Int.le.refl"),
        ),
        _theorem(
            "lt_to_le", _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_lt(a, b), _le(a, b)))),
            _app("Int.le.strict"),
        ),
    ]


def _negative_irrefl():
    from .arithmetic_compact import _MAGNITUDE, _int_literal, _magnitude_literal
    from .arithmetic_order_nominal_zero import _neg, _not, _succ
    from .arithmetic_induction import _transport

    def claim(m):
        return _not(_lt(_neg(m), _neg(m)))

    def step(m, ih):
        v = _neg(_succ(m))
        previous = _neg(m)
        next_v = _next(v)
        path = _app("Int.negSuccStep", m)
        return _lambda(_lt(v, v), lambda cyclic: _app(
            ih, _transport(
                _INT, next_v, previous, path, lambda endpoint: _lt(endpoint, endpoint),
                _app("Int.lt.shiftBoth", v, v, cyclic),
            ),
        ))

    negative_one = _int_literal(-1)
    zero_magnitude = _magnitude_literal(0)
    return _theorem(
        "Int.lt.negativeIrrefl", _pi(_MAGNITUDE, claim),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.induction", _lambda(_MAGNITUDE, claim),
            _lambda(_lt(negative_one, negative_one), lambda bad: _app(
                "Int.noPositiveLtZero", zero_magnitude, _app("Int.lt.shiftBoth", negative_one, negative_one, bad),
            )),
            _lambda(_MAGNITUDE, lambda n: _lambda(claim(n), lambda ih: step(n, ih))),
            m,
        )),
    )


def _lt_irrefl():
    from .arithmetic_compact import _MAGNITUDE
    from .arithmetic_order_nominal import _nonneg_intro
    from .arithmetic_order_nominal_zero import _not, _pos

    def claim(a):
        return _not(_lt(a, a))

    def at_nonnegative(m):
        a = _pos(m)
        return _lambda(_lt(a, a), lambda cyclic: _app(
            "Int.lt.negativeIrrefl", m,
            _app("Int.lt.reverseNonnegative", a, a, cyclic, _nonneg_intro(m)),
        ))

    return _theorem(
        "lt_irrefl", _pi(_INT, claim), _lambda(_INT, lambda a: _app(
            "Int.rec0", _lambda(_INT, claim),
            _lambda(_MAGNITUDE, at_nonnegative),
            _lambda(_MAGNITUDE, lambda m: _app("Int.lt.negativeIrrefl", m)), a,
        )),
    )


def _lt_neq():
    from .arithmetic_induction import _eq, _transport
    from .arithmetic_order_nominal_zero import _not

    def claim(a, b):
        return _arrow(_lt(a, b), _not(_eq(_INT, a, b)))

    def proof(a, b):
        return _lambda(_lt(a, b), lambda strict: _lambda(_eq(_INT, a, b), lambda equal: _app(
            _transport(
                _INT, a, b, equal, lambda x: _not(_lt(a, x)), _app("lt_irrefl", a),
            ),
            strict,
        )))

    return _theorem("lt_neq", _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
                    _lambda(_INT, lambda a: _lambda(_INT, lambda b: proof(a, b))))


def _le_antisymm():
    from .arithmetic_induction import _eq, _refl
    from .arithmetic_order_nominal_zero import _from_false

    def claim(a, b):
        return _arrow(_le(b, a), _eq(_INT, a, b))

    def proof(a, b, evidence):
        return _cases(
            "Int.le", a, b, evidence, claim,
            _lambda(_INT, lambda x: _lambda(_le(x, x), lambda _: _refl(_INT, x))),
            _lambda(_INT, lambda x: _lambda(_INT, lambda y: _lambda(
                _lt(x, y), lambda before: _lambda(_le(y, x), lambda after: _from_false(
                    _eq(_INT, x, y), _app("lt_irrefl", x, _app("lt_le_trans", x, y, x, before, after)),
                )),
            ))),
        )

    return _theorem(
        "le_antisymm",
        _pi(_INT, lambda a: _pi(_INT, lambda b: _arrow(_le(a, b), claim(a, b)))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _le(a, b), lambda evidence: proof(a, b, evidence),
        ))),
    )


def _nominal_canonical_order_declarations():
    return [*_order_introductions(), _negative_irrefl(), _lt_irrefl(), _lt_neq(), _le_antisymm(), *_ordered_cases_laws()]


def _ordered_cases_laws():
    from .arithmetic_induction import _eq, _transport
    from .arithmetic_order_nominal_trichotomy import _cases as choose, _left, _or, _right
    from .arithmetic_order_nominal_zero import _from_false, _not

    def make(name, claim, proof):
        return _theorem(
            name, _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
            _lambda(_INT, lambda a: _lambda(_INT, lambda b: proof(a, b))),
        )

    def split(a, b, goal, less, equal, greater):
        lt, eq, gt = _lt(a, b), _eq(_INT, a, b), _lt(b, a)
        return choose(
            lt, _or(eq, gt), goal, less,
            lambda remaining: choose(eq, gt, goal, equal, greater, remaining),
            _app("lt_trichotomy", a, b),
        )

    def eq_implies_le(a, b, equality):
        return _transport(_INT, a, b, equality, lambda x: _le(a, x), _app("le_refl", a))

    def total(a, b):
        le, ge = _le(a, b), _le(b, a)
        return split(
            a, b, _or(le, ge),
            lambda before: _left(le, ge, _app("lt_to_le", a, b, before)),
            lambda equality: _left(le, ge, eq_implies_le(a, b, equality)),
            lambda after: _right(le, ge, _app("lt_to_le", b, a, after)),
        )

    def not_lt_le(a, b):
        return _lambda(_not(_lt(a, b)), lambda not_before: split(
            a, b, _le(b, a),
            lambda before: _from_false(_le(b, a), _app(not_before, before)),
            lambda equality: _transport(_INT, a, b, equality, lambda x: _le(x, a), _app("le_refl", a)),
            lambda after: _app("lt_to_le", b, a, after),
        ))

    return [
        make("le_total", lambda a, b: _or(_le(a, b), _le(b, a)), total),
        make("not_lt_le", lambda a, b: _arrow(_not(_lt(a, b)), _le(b, a)), not_lt_le),
    ]
