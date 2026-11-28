"""Explicit constructors for the frozen foundation wire protocol."""
from __future__ import annotations

import json
from typing import Any

FORMAT = "logos-proof-v2"
FOUNDATION = "logos-foundation-v1"
Term = dict[str, Any]
Declaration = dict[str, Any]


def var(index: int) -> Term:
    return {"tag": "var", "index": index}


def global_(id_: str) -> Term:
    return {"tag": "global", "id": id_}


def universe(level: int) -> Term:
    return {"tag": "universe", "level": level}


def pi(domain: Term, body: Term) -> Term:
    return {"tag": "pi", "domain": domain, "body": body}


def lam(domain: Term, body: Term) -> Term:
    return {"tag": "lambda", "domain": domain, "body": body}


def app(function: Term, *arguments: Term) -> Term:
    for argument in arguments:
        function = {"tag": "app", "function": function, "argument": argument}
    return function


def lift(term: Term, amount: int = 1, cutoff: int = 0) -> Term:
    """Shift free indices from cutoff, traversing binder annotations as well."""
    match term["tag"]:
        case "var" if term["index"] >= cutoff:
            index = term["index"] + amount
            if index < cutoff:
                raise ValueError("local escapes its scope")
            return var(index)
        case "lambda" | "pi":
            return {
                **term,
                "domain": lift(term["domain"], amount, cutoff),
                "body": lift(term["body"], amount, cutoff + 1),
            }
        case "app":
            return app(lift(term["function"], amount, cutoff),
                       lift(term["argument"], amount, cutoff))
        case _:
            return term


def instantiate(body: Term, argument: Term, depth: int = 0) -> Term:
    """Open a binder with an argument from the outer context."""
    match body["tag"]:
        case "var" if body["index"] == depth:
            return lift(argument, depth)
        case "var" if body["index"] > depth:
            return var(body["index"] - 1)
        case "lambda" | "pi":
            return {
                **body,
                "domain": instantiate(body["domain"], argument, depth),
                "body": instantiate(body["body"], argument, depth + 1),
            }
        case "app":
            return app(instantiate(body["function"], argument, depth),
                       instantiate(body["argument"], argument, depth))
        case _:
            return body


def definition(id_: str, type_: Term, body: Term) -> Declaration:
    return {"kind": "definition", "id": id_, "type": type_, "body": body}


def theorem(id_: str, type_: Term, body: Term) -> Declaration:
    return {"kind": "theorem", "id": id_, "type": type_, "body": body}


def postulate(id_: str, type_: Term, origin: str) -> Declaration:
    return {"kind": "postulate", "id": id_, "type": type_, "origin": origin}


def inductive(id_: str, parameters: list[Term], indices: list[Term], sort: int,
              constructors: list[dict], eliminators: list[dict]) -> Declaration:
    return {"kind": "inductive", "id": id_, "parameters": parameters,
            "indices": indices, "sort": sort, "constructors": constructors,
            "eliminators": eliminators}


def encode(declarations: list[Declaration], target: str, *,
           program_ref: str | None = None) -> bytes:
    return (json.dumps({
        "format": FORMAT, "foundation": FOUNDATION,
        "declarations": declarations, "target": target, "program_ref": program_ref,
    }, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")
