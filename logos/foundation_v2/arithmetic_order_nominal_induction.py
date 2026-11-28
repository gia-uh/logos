"""Signed lower-bound induction by eliminating nominal order evidence."""

from .arithmetic import _INT, _app, _arrow, _global, _lambda, _pi, _theorem, _universe
from .arithmetic_compact import _int_literal
from .arithmetic_order_nominal import _le, _lt, _next
from .arithmetic_order_nominal_laws import _cases

_FALSE = _global("logic.False")
_ONE = _int_literal(1)


def _step_type(predicate, lower):
    return _pi(_INT, lambda i: _arrow(
        _le(lower, i), _arrow(_app(predicate, i), _app(predicate, _app("Int.add", i, _ONE))),
    ))


def _apply_step(lower, base, step):
    return _app(step, lower, _app("Int.le.refl", lower), base)


def _induction_on_strict_order(predicate, lower, upper, evidence, sort):
    def motive(lo, hi):
        return _arrow(_app(predicate, lo), _arrow(_step_type(predicate, lo), _app(predicate, hi)))

    def advance_restriction(lo, advance):
        return _lambda(_INT, lambda i: _lambda(
            _le(_next(lo), i), lambda bound: _app(
                advance, i, _app("Int.le.strict", lo, i, _app(
                    "lt_le_trans", lo, _next(lo), i, _app("Int.lt.next", lo), bound,
                )),
            ),
        ))

    def next_case(lo):
        return _lambda(_app(predicate, lo), lambda base: _lambda(
            _step_type(predicate, lo), lambda advance: _apply_step(lo, base, advance),
        ))

    def more_case(lo, hi):
        return _lambda(_lt(_next(lo), hi), lambda _: _lambda(
            motive(_next(lo), hi), lambda ih: _lambda(
                _app(predicate, lo), lambda base: _lambda(
                    _step_type(predicate, lo), lambda advance: _app(
                        ih, _apply_step(lo, base, advance), advance_restriction(lo, advance),
                    ),
                ),
            ),
        ))

    return _cases(
        "Int.lt", lower, upper, evidence, motive,
        _lambda(_INT, next_case), _lambda(_INT, lambda lo: _lambda(_INT, lambda hi: more_case(lo, hi))),
        sort=sort,
    )


def _signed_lower_bound_induction(sort):
    predicate_type = _arrow(_INT, _universe(sort))

    def bind(make, body):
        return make(_INT, lambda lo: make(predicate_type, lambda predicate: make(
            _app(predicate, lo), lambda base: make(_step_type(predicate, lo), lambda advance: make(
                _INT, lambda i: make(_le(lo, i), lambda within: body(predicate, lo, i, within, base, advance)),
            )),
        )))

    def proof(predicate, lo, i, within, base, advance):
        def motive(a, b):
            return _arrow(_app(predicate, a), _arrow(_step_type(predicate, a), _app(predicate, b)))

        return _app(_cases(
            "Int.le", lo, i, within, motive,
            _lambda(_INT, lambda a: _lambda(_app(predicate, a), lambda at_a: _lambda(
                _step_type(predicate, a), lambda _: at_a,
            ))),
            _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
                _lt(a, b), lambda evidence: _induction_on_strict_order(predicate, a, b, evidence, sort),
            ))),
            sort=sort,
        ), base, advance)

    return _theorem(
        "Int.inductFrom" if sort == 0 else f"Int.inductFrom.{sort}",
        bind(_pi, lambda predicate, _, i, within, base, advance: _app(predicate, i)),
        bind(_lambda, proof),
    )


def _le_excludes_reverse_strict():
    def claim(a, b):
        return _arrow(_le(a, b), _arrow(_lt(b, a), _FALSE))

    return _theorem(
        "le_not_lt", _pi(_INT, lambda a: _pi(_INT, lambda b: claim(a, b))),
        _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
            _le(a, b), lambda ordered: _lambda(
                _lt(b, a), lambda reversed_: _app(
                    "lt_irrefl", b, _app("lt_le_trans", b, a, b, reversed_, ordered),
                ),
            ),
        ))),
    )


def _nominal_signed_lower_bound_declarations():
    return [_signed_lower_bound_induction(0), _signed_lower_bound_induction(1), _le_excludes_reverse_strict()]


def _literal_lower_bound(lower):
    from .arithmetic import _ZERO, _succ
    from .arithmetic_compact import _MAGNITUDE, _POSITIVE, _positive
    from .arithmetic_induction import _from_nat, _preimage_eliminate
    from .arithmetic_least import _nat_induct

    literal = _int_literal(lower)

    def at_int(i):
        return _arrow(_arrow(_lt(i, literal), _FALSE), _le(literal, i))

    def magnitude(n):
        return _app("Int.nonneg", _from_nat(n))

    def offset(n, count):
        for _ in range(count):
            n = _succ(n)
        return n

    def clear_impossible(i, contradiction):
        return _app("logic.False.elim.0", _lambda(_FALSE, lambda _: _le(literal, i)), contradiction)

    def positive_lt_bound(i):
        below = _app("Int.lt.next", _int_literal(i))
        if i + 1 == lower:
            return below
        return _app("Int.lt.prepend", _int_literal(i), literal, positive_lt_bound(i + 1))

    def at_or_above(n):
        def result(k):
            return _le(literal, magnitude(offset(k, lower)))

        return _nat_induct(
            result, _app("Int.le.refl", literal),
            lambda k, ih: _app("Int.le.raiseRight", literal, magnitude(offset(k, lower)), ih),
            n,
        )

    def positive_cases(n, count):
        if count == lower:
            return _lambda(_arrow(_lt(magnitude(offset(n, count)), literal), _FALSE), lambda _: at_or_above(n))

        known = _int_literal(count)
        zero_case = _lambda(_arrow(_lt(known, literal), _FALSE), lambda reject: clear_impossible(
            known, _app(reject, positive_lt_bound(count)),
        ))
        return _nat_induct(
            lambda k: at_int(magnitude(offset(k, count))),
            zero_case, lambda k, _: positive_cases(k, count + 1), n,
        )

    def nonnegative(m):
        def claim(k):
            return at_int(_app("Int.nonneg", k))

        def witness(n):
            return positive_cases(n, 0)

        return _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, claim), witness(_ZERO),
            _lambda(_POSITIVE, lambda p: _preimage_eliminate(
                _positive(p), _app("Positive.preimage", p), claim, witness,
            )),
            m,
        )

    def negative(m):
        i = _app("Int.negSucc", m)
        return _lambda(_arrow(_lt(i, literal), _FALSE), lambda reject: clear_impossible(
            i, _app(reject, _app(
                "lt_trans", i, _int_literal(0), literal,
                _app("Int.negSuccLtZero", m), positive_lt_bound(0),
            )),
        ))

    return _theorem(
        f"Int.le{lower}OfNoLt", _pi(_INT, at_int),
        _lambda(_INT, lambda i: _app(
            "Int.rec0", _lambda(_INT, at_int),
            _lambda(_MAGNITUDE, nonnegative), _lambda(_MAGNITUDE, negative), i,
        )),
    )


def _nominal_literal_lower_bound_declarations():
    return [_literal_lower_bound(1), _literal_lower_bound(2)]
