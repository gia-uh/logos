"""Constructive least witnesses on signed intervals with a predicate decision."""

from .arithmetic import _INT, _app, _arrow, _inductive, _lambda, _pi, _theorem, _universe
from .arithmetic_induction import _eq, _refl, _transport
from .arithmetic_order import _not, _or
from .arithmetic_order_nominal import _le, _lt, _next
from .arithmetic_order_nominal_laws import _cases
from .arithmetic_order_nominal_trichotomy import _cases as _or_cases

_PREDICATE = _arrow(_INT, _universe())
_AND = "logic.And.0.0"
_EXISTS = "logic.Exists.0.0"


def _boundary(predicate, lower, candidate):
    return _pi(_INT, lambda prior: _arrow(
        _le(lower, prior), _arrow(_lt(prior, candidate), _not(_app(predicate, prior))),
    ))


def _body(predicate, lower, candidate):
    return _app(
        _AND, _le(lower, candidate),
        _app(_AND, _app(predicate, candidate), _boundary(predicate, lower, candidate)),
    )


def _least(predicate, lower):
    return _app("Int.leastWitness", predicate, lower)


def _witness(predicate, lower, candidate, meets_lower, member, earlier):
    return _app("Int.leastWitness.intro", predicate, lower, candidate, meets_lower, member, earlier)


def _least_witness_family():
    telescope = _pi(_PREDICATE, lambda p: _pi(_INT, lambda lo: _pi(
        _INT, lambda candidate: _pi(_le(lo, candidate), lambda _: _pi(
            _app(p, candidate), lambda _: _arrow(_boundary(p, lo, candidate), _universe()),
        )),
    )))
    domains = []
    while telescope["tag"] == "pi":
        domains.append(telescope["domain"])
        telescope = telescope["body"]
    family = _inductive("Int.leastWitness", [("Int.leastWitness.intro", domains[2:], ())])
    return {**family, "parameters": domains[:2]}


def _least_at_lower():
    def body(predicate, lower, member):
        minimum = _lambda(_INT, lambda earlier: _lambda(
            _le(lower, earlier), lambda above: _lambda(
                _lt(earlier, lower), lambda below: _lambda(
                    _app(predicate, earlier), lambda _: _app("le_not_lt", lower, earlier, above, below),
                ),
            ),
        ))
        return _witness(predicate, lower, lower, _app("Int.le.refl", lower), member, minimum)

    return _theorem(
        "Int.leastAtLower",
        _pi(_PREDICATE, lambda p: _pi(_INT, lambda lo: _arrow(_app(p, lo), _least(p, lo)))),
        _lambda(_PREDICATE, lambda p: _lambda(_INT, lambda lo: _lambda(
            _app(p, lo), lambda member: body(p, lo, member),
        ))),
    )


def _extend_lower_exclusion():
    def claim(p, lo, chosen):
        return _arrow(_not(_app(p, lo)), _arrow(_boundary(p, _next(lo), chosen), _boundary(p, lo, chosen)))

    def proof(p, lo, chosen, reject, previous):
        def motive(a, b):
            return _arrow(
                _eq(_INT, lo, a), _arrow(_lt(b, chosen), _not(_app(p, b))),
            )

        def on_equal(x):
            return _lambda(_eq(_INT, lo, x), lambda same: _lambda(
                _lt(x, chosen), lambda _: _transport(
                    _INT, lo, x, same, lambda prior: _not(_app(p, prior)), reject,
                ),
            ))

        def on_strict(a, b, before):
            return _lambda(_eq(_INT, lo, a), lambda same: _lambda(
                _lt(b, chosen), lambda below: _app(previous, b, _transport(
                    _INT, a, lo, _app("eq_symm", lo, a, same),
                    lambda x: _le(_next(x), b), _app("Int.lt.cutLeft", a, b, before),
                ), below),
            ))

        return _lambda(_INT, lambda i: _lambda(_le(lo, i), lambda above: _app(
            _cases(
                "Int.le", lo, i, above, motive, _lambda(_INT, on_equal),
                _lambda(_INT, lambda a: _lambda(_INT, lambda b: _lambda(
                    _lt(a, b), lambda before: on_strict(a, b, before),
                ))),
            ),
            _refl(_INT, lo),
        )))

    return _theorem(
        "Int.extendLowerExclusion",
        _pi(_PREDICATE, lambda p: _pi(_INT, lambda lo: _pi(_INT, lambda w: claim(p, lo, w)))),
        _lambda(_PREDICATE, lambda p: _lambda(_INT, lambda lo: _lambda(_INT, lambda w: _lambda(
            _not(_app(p, lo)), lambda reject: _lambda(
                _boundary(p, _next(lo), w), lambda earlier: proof(p, lo, w, reject, earlier),
            ),
        )))),
    )


def _lower_least():
    def lemma(p, lo):
        return _arrow(_not(_app(p, lo)), _arrow(_least(p, _next(lo)), _least(p, lo)))

    def proof(p, lo, reject, evidence):
        next_ = _next(lo)

        def consume(chosen, bound, member, earlier):
            widened = _app("Int.le.strict", lo, chosen, _app(
                "lt_le_trans", lo, next_, chosen, _app("Int.lt.next", lo), bound,
            ))
            return _witness(
                p, lo, chosen, widened, member,
                _app("Int.extendLowerExclusion", p, lo, chosen, reject, earlier),
            )

        return _app(
            "Int.leastWitness.rec0", p, next_,
            _lambda(_least(p, next_), lambda _: _least(p, lo)),
            _lambda(_INT, lambda chosen: _lambda(_le(next_, chosen), lambda bound: _lambda(
                _app(p, chosen), lambda member: _lambda(
                    _boundary(p, next_, chosen), lambda earlier: consume(chosen, bound, member, earlier),
                ),
            ))),
            evidence,
        )

    return _theorem(
        "Int.lowerLeast",
        _pi(_PREDICATE, lambda p: _pi(_INT, lambda lo: lemma(p, lo))),
        _lambda(_PREDICATE, lambda p: _lambda(_INT, lambda lo: _lambda(
            _not(_app(p, lo)), lambda reject: _lambda(
                _least(p, _next(lo)), lambda exists: proof(p, lo, reject, exists),
            ),
        ))),
    )


def _decides(predicate):
    return _pi(_INT, lambda i: _or(_app(predicate, i), _not(_app(predicate, i))))


def _bounded_least():
    def from_strict(p, decide, lower, upper, evidence):
        def motive(lo, hi):
            return _arrow(_app(p, hi), _least(p, lo))

        def search(lo, later):
            judgment = _app(p, lo)
            return _or_cases(
                judgment, _not(judgment), _least(p, lo),
                lambda member: _app("Int.leastAtLower", p, lo, member),
                lambda reject: _app("Int.lowerLeast", p, lo, reject, later),
                _app(decide, lo),
            )

        def next_case(lo):
            return _lambda(_app(p, _next(lo)), lambda proof: search(
                lo, _app("Int.leastAtLower", p, _next(lo), proof),
            ))

        def more_case(lo, hi):
            return _lambda(_lt(_next(lo), hi), lambda _: _lambda(
                motive(_next(lo), hi), lambda ih: _lambda(
                    _app(p, hi), lambda proof: search(lo, _app(ih, proof)),
                ),
            ))

        return _cases(
            "Int.lt", lower, upper, evidence, motive, _lambda(_INT, next_case),
            _lambda(_INT, lambda lo: _lambda(_INT, lambda hi: more_case(lo, hi))),
        )

    def from_le(p, decide, lower, upper, evidence):
        return _cases(
            "Int.le", lower, upper, evidence, lambda lo, hi: _arrow(_app(p, hi), _least(p, lo)),
            _lambda(_INT, lambda lo: _app("Int.leastAtLower", p, lo)),
            _lambda(_INT, lambda lo: _lambda(_INT, lambda hi: _lambda(
                _lt(lo, hi), lambda before: from_strict(p, decide, lo, hi, before),
            ))),
        )

    def bind(make, at_bound):
        return make(_INT, lambda lo: make(_PREDICATE, lambda p: make(
            _decides(p), lambda decide: make(_INT, lambda hi: make(
                _le(lo, hi), lambda ordered: at_bound(p, decide, lo, hi, ordered),
            )),
        )))

    return _theorem(
        "Int.boundedLeastWitness",
        bind(_pi, lambda p, _, lo, hi, order: _arrow(_app(p, hi), _least(p, lo))),
        bind(_lambda, from_le),
    )


def _bounded_least_existential():
    def claim(p, lo):
        return _app(_EXISTS, _INT, _lambda(_INT, lambda i: _body(p, lo, i)))

    def pack(p, lo, hi, ordered, decide, member):
        def method(w, lower, has_property, earlier):
            property_ = _app(p, w)
            boundary = _boundary(p, lo, w)
            pair = _app(f"{_AND}.intro", property_, boundary, has_property, earlier)
            return _app(
                f"{_EXISTS}.intro", _INT, _lambda(_INT, lambda i: _body(p, lo, i)), w,
                _app(f"{_AND}.intro", _le(lo, w), _app(_AND, property_, boundary), lower, pair),
            )

        return _app(
            "Int.leastWitness.rec0", p, lo,
            _lambda(_least(p, lo), lambda _: claim(p, lo)),
            _lambda(_INT, lambda w: _lambda(_le(lo, w), lambda lower: _lambda(
                _app(p, w), lambda value: _lambda(
                    _boundary(p, lo, w), lambda earlier: method(w, lower, value, earlier),
                ),
            ))),
            _app("Int.boundedLeastWitness", lo, p, decide, hi, ordered, member),
        )

    def bind(make, method):
        return make(_INT, lambda lo: make(_PREDICATE, lambda p: make(
            _decides(p), lambda decide: make(_INT, lambda hi: make(
                _le(lo, hi), lambda ordered: make(
                    _app(p, hi), lambda member: method(p, lo, hi, ordered, decide, member),
                ),
            )),
        )))

    return _theorem(
        "Int.boundedLeast",
        bind(_pi, lambda p, lo, hi, ordered, decide, member: claim(p, lo)),
        bind(_lambda, pack),
    )


def _nominal_bounded_least_declarations():
    return [
        _least_witness_family(), _least_at_lower(), _extend_lower_exclusion(), _lower_least(),
        _bounded_least(), _bounded_least_existential(), _legacy_least_from_one_when_bounded(),
    ]


def _legacy_least_from_one_when_bounded():
    from .arithmetic_compact import _int_literal

    one = _int_literal(1)

    def above(candidate):
        return _not(_lt(candidate, one))

    def member(p, candidate):
        return _app(_AND, above(candidate), _app(p, candidate))

    def accepts(candidate, previous):
        return _app(_AND, above(previous), _lt(previous, candidate))

    def minimum(p, candidate):
        return _pi(_INT, lambda previous: _arrow(accepts(candidate, previous), _not(_app(p, previous))))

    def result_body(p, candidate):
        return _app(_AND, member(p, candidate), minimum(p, candidate))

    def assumption(p):
        return _app(_EXISTS, _INT, _lambda(_INT, lambda v: member(p, v)))

    def conclusion(p):
        return _app(_EXISTS, _INT, _lambda(_INT, lambda v: result_body(p, v)))

    def pair(first, second, output, combine, evidence):
        return _app(
            f"{_AND}.elim.0", first, second, _lambda(_app(_AND, first, second), lambda _: output),
            _lambda(first, lambda x: _lambda(second, lambda y: combine(x, y))), evidence,
        )

    def finish(p, bounded, witness, lower, proof, before):
        predicate = _app(p, witness)
        witness_member = _app(
            f"{_AND}.intro", above(witness), predicate, _app("le_not_lt", one, witness, lower), proof,
        )

        def no_previous(previous):
            output = _not(_app(p, previous))
            return _lambda(accepts(witness, previous), lambda earlier: pair(
                above(previous), _lt(previous, witness), output,
                lambda _, below: _lambda(_app(p, previous), lambda property_at_previous: _app(
                    before, previous, _app(bounded, previous, property_at_previous), below, property_at_previous,
                )),
                earlier,
            ))

        return _app(
            f"{_EXISTS}.intro", _INT, _lambda(_INT, lambda v: result_body(p, v)), witness,
            _app(
                f"{_AND}.intro", member(p, witness), minimum(p, witness),
                witness_member, _lambda(_INT, no_previous),
            ),
        )

    def check_witness(p, decide, bounded, w, membership):
        def search(_, value):
            return _app(
                "Int.leastWitness.rec0", p, one,
                _lambda(_least(p, one), lambda _: conclusion(p)),
                _lambda(_INT, lambda candidate: _lambda(
                    _le(one, candidate), lambda lower: _lambda(
                        _app(p, candidate), lambda proof: _lambda(
                            _boundary(p, one, candidate), lambda before: finish(p, bounded, candidate, lower, proof, before),
                        ),
                    ),
                )),
                _app("Int.boundedLeastWitness", one, p, decide, w, _app(bounded, w, value), value),
            )

        return pair(above(w), _app(p, w), conclusion(p), search, membership)

    def proof(p, decide, bounded, existence):
        return _app(
            f"{_EXISTS}.elim.0", _INT, _lambda(_INT, lambda v: member(p, v)),
            _lambda(assumption(p), lambda _: conclusion(p)),
            _lambda(_INT, lambda w: _lambda(
                member(p, w), lambda membership: check_witness(p, decide, bounded, w, membership),
            )),
            existence,
        )

    def within(p):
        return _pi(_INT, lambda i: _arrow(_app(p, i), _le(one, i)))

    return _theorem(
        "Int.leastFromOneWhenBounded",
        _pi(_PREDICATE, lambda p: _arrow(_decides(p), _arrow(within(p), _arrow(assumption(p), conclusion(p))))),
        _lambda(_PREDICATE, lambda p: _lambda(_decides(p), lambda decide: _lambda(
            within(p), lambda bounded: _lambda(
                assumption(p), lambda existence: proof(p, decide, bounded, existence),
            ),
        ))),
    )
