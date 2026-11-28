"""Predicative logical families with kernel-generated eliminators."""
from .wire import app, global_, inductive, lam, lift, pi, universe, var


class Logic:
    """Install only the concrete family instances used by an artifact."""

    def __init__(self, add):
        self._add = add
        self._families = {}

    def _family(self, name, parameters, indices, sort, constructors):
        id_ = f"logic.{name}"
        if id_ not in self._families:
            declaration = inductive(
                id_, parameters, indices, sort,
                [{"id": f"{id_}.{suffix}", "fields": fields, "indices": result}
                 for suffix, fields, result in constructors],
                [],
            )
            self._add(declaration)
            self._families[id_] = declaration
        return global_(id_)

    def false(self):
        return self._family("False", [], [], 0, [])

    def unit(self):
        return self._family("True", [], [], 0, [("intro", [], [])])

    def pair(self, left_level, right_level, *, sum_=False):
        name = "Or" if sum_ else "And"
        constructors = ([("left", [var(1)], []), ("right", [var(0)], [])]
                        if sum_ else [("intro", [var(1), var(1)], [])])
        return self._family(
            f"{name}.{left_level}.{right_level}",
            [universe(left_level), universe(right_level)], [],
            max(left_level, right_level), constructors,
        )

    def exists(self, domain_level, body_level):
        return self._family(
            f"Exists.{domain_level}.{body_level}",
            [universe(domain_level), pi(var(0), universe(body_level))], [],
            max(domain_level, body_level),
            [("intro", [var(1), app(var(1), var(0))], [])],
        )

    def equality(self, level):
        return self._family(
            f"Eq.{level}", [universe(level), var(0)], [var(1)], level,
            [("refl", [], [var(0)])],
        )

    @staticmethod
    def constructor(family, suffix):
        """Refer to a constructor from one of the installed family blocks."""
        return global_(f"{family['id']}.{suffix}")

    def eliminate(self, family, level, *arguments):
        id_ = f"{family['id']}.elim.{level}"
        eliminators = self._families[family["id"]]["eliminators"]
        entry = {"id": id_, "sort": level}
        if entry not in eliminators:
            eliminators.append(entry)
        return app(global_(id_), *arguments)

    def transport(self, domain, level, left, right, equality, predicate, proof,
                  output):
        """Transport along Eq with a predicate body under one value binder."""
        family = self.equality(level)
        equality_domain = app(family, lift(domain), lift(left), var(0))
        motive = lam(domain, lam(equality_domain, lift(predicate)))
        return self.eliminate(family, output, domain, left, motive, proof,
                              right, equality)
