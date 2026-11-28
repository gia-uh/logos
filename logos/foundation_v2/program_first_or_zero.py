"""Native translation of the archived first-or-zero source theorem."""
from hashlib import sha256
import inspect
import json
from pathlib import Path

from logos.expr import Lit
from logos.kernel import Refl
from logos.portable import artifact_bytes, statement_declarations

from .programs import _check_program
from .receipts import _check_regenerated_claim


_ARCHIVE = "95e9d7cda99e7e63975e8a0517ec416df6d1a6cc4808e1a9d261dff4b1a5300b"
_SOURCE = "300b0c977b998ef53082e48e9bb133059ea56518b92910bb3a65871aaabaf10c"


def _first_or_zero_declarations():
    from .arithmetic import _app, _arrow, _definition, _global, _lambda, _pi, _theorem
    from .arithmetic_compact import _INT, _MAGNITUDE, _POSITIVE, _int_literal
    from .arithmetic_induction import _eq, _mag_succ, _transport
    from .arithmetic_order import _TT, _int_lt
    from .sequence import _SEQ, _seq_rec

    zero = _int_literal(0)
    nil = _global("Seq.nil")
    function = "program.firstOrZero"
    provider = "program.firstOrZero.contract"
    conjunction = "logic.And.0.0"
    disjunction = "logic.Or.0.0"
    false = _global("logic.False")

    def length(xs):
        return _app("Seq.len", xs)

    def nth(xs):
        return _app("Seq.nth", xs, zero)

    def components(xs, result):
        empty = _eq(_INT, length(xs), zero)
        nonempty = _int_lt(zero, length(xs))
        returns_zero = _eq(_INT, result, zero)
        returns_first = _eq(_INT, result, nth(xs))
        return empty, nonempty, returns_zero, returns_first

    def contracts(xs, result):
        empty, nonempty, returns_zero, returns_first = components(xs, result)
        return (_app(disjunction, returns_zero, returns_first),
                _arrow(empty, returns_zero), _arrow(nonempty, returns_first))

    def observed(xs, result):
        return _eq(_INT, result, _app(function, xs))

    def claim(xs):
        def conclusion(result):
            either, when_empty, when_nonempty = contracts(xs, result)
            return _app(conjunction, either, _app(conjunction, when_empty, when_nonempty))
        return _pi(_INT, lambda result: _arrow(observed(xs, result), conclusion(result)))

    def branch(xs, empty_case, positive_length=None):
        def proof(result, returned):
            empty, nonempty, returns_zero, returns_first = components(xs, result)
            either, when_empty, when_nonempty = contracts(xs, result)
            side = "left" if empty_case else "right"
            alternative = _app(f"{disjunction}.{side}", returns_zero, returns_first, returned)

            def empty_result(equal):
                if empty_case:
                    return returned
                impossible = _transport(_INT, length(xs), zero, equal,
                                        lambda n: _int_lt(zero, n), positive_length)
                contradiction = _app("program.zero.ltIrrefl", impossible)
                return _app("logic.False.elim.0", _lambda(false, lambda _: returns_zero), contradiction)

            exact = _app(f"{conjunction}.intro", when_empty, when_nonempty,
                         _lambda(empty, empty_result), _lambda(nonempty, lambda _: returned))
            return _app(f"{conjunction}.intro", either, _app(conjunction, when_empty, when_nonempty),
                        alternative, exact)

        return _lambda(_INT, lambda result: _lambda(observed(xs, result), lambda result_eq: proof(result, result_eq)))

    def length_positive(m):
        return _int_lt(zero, _app("Int.nonneg", _mag_succ(m)))

    positive = _theorem(
        "program.firstOrZero.positiveLength",
        _pi(_MAGNITUDE, length_positive),
        _lambda(_MAGNITUDE, lambda m: _app(
            "Magnitude.rec0", _lambda(_MAGNITUDE, length_positive), _TT,
            _lambda(_POSITIVE, lambda _: _TT), m,
        )),
    )

    first = _definition("program.first", _arrow(_SEQ, _INT), _lambda(_SEQ, nth))
    definition = _definition(function, _arrow(_SEQ, _INT), _lambda(_SEQ, lambda xs: _seq_rec(
        _INT, zero, _lambda(_INT, lambda head: _lambda(_SEQ, lambda tail: _lambda(
            _INT, lambda _: _app("program.first", _app("Seq.cons", head, tail)),
        ))), xs,
    )))

    def nonempty(head, tail):
        xs = _app("Seq.cons", head, tail)
        pos = _app("program.firstOrZero.positiveLength", _app("Seq.magnitudeLen", tail))
        return _lambda(claim(tail), lambda _: branch(xs, False, pos))

    theorem = _theorem(provider, _pi(_SEQ, claim), _lambda(_SEQ, lambda xs: _app(
        "Seq.rec0", _lambda(_SEQ, claim), branch(nil, True),
        _lambda(_INT, lambda head: _lambda(_SEQ, lambda tail: nonempty(head, tail))), xs,
    )))
    return [first, definition, positive, theorem]


def _replay_first_or_zero(function, archive: bytes | Path, *, checker, cwd, artifact=None):
    from .legacy_math import _legacy_translator, require
    from .program_evidence import _program_registry
    from .translate import Proof

    raw = archive if isinstance(archive, bytes) else archive.read_bytes()
    if sha256(raw).hexdigest() != _ARCHIVE:
        raise ValueError("first-or-zero archive differs from frozen row 62")
    source_path = inspect.getsourcefile(function)
    if source_path is None or sha256(Path(source_path).read_bytes()).hexdigest() != _SOURCE:
        raise ValueError("first-or-zero source differs from frozen example")
    original = json.loads(raw)
    statement = function.statement
    live = json.loads(artifact_bytes(original["name"], statement, statement_declarations(statement), Refl(Lit(0))))
    if live["target"] != original["target"] or live["functions"] != original["functions"][:1]:
        raise ValueError("first-or-zero target or function differs from the source contract")
    programs = _check_program(function, checker=checker, cwd=cwd)
    source_ref = "python:first_or_zero:" + sha256(raw + b"\0" + "\n".join(
        item.source_ref for item in programs
    ).encode()).hexdigest()

    def bind_functions(translator, entries, scope):
        function, callee = entries
        seq, _ = translator.sort("seq", scope)
        integer, level = translator.sort("int", scope)
        head = require(translator, "program.firstOrZero")
        first = require(translator, "program.first")
        translator.legacy_functions = {
            function["id"]: (head, (), [seq], integer, level),
            callee["id"]: (first, (), [seq], integer, level),
        }

    def imported_program(translator, node, scope):
        if node != original["proof"]:
            raise ValueError("unexpected first-or-zero program reference")
        claim, level = translator.formula(live["target"], scope)
        translator.logic.eliminate(translator.logic.equality(0), 0)
        translator.logic.eliminate(translator.logic.false(), 0)
        return Proof(require(translator, "program.firstOrZero.contract"), claim, level)

    translator = _legacy_translator(
        math_registry=lambda: _program_registry() + _first_or_zero_declarations(),
        bundle_handlers={"functions": bind_functions},
        proof_handlers={"program_ref": imported_program},
        abstract_globals=(),
    )
    bundle = {**live, "functions": original["functions"], "proof": original["proof"]}
    expected = translator.translate(bundle, program_ref=source_ref)
    return _check_regenerated_claim(expected, expected if artifact is None else artifact, checker=checker, cwd=cwd)
