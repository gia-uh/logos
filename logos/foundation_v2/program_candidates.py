"""Build native replay inputs from the frozen source VC and original evidence."""
from hashlib import sha256
import json

from .receipts import _check_regenerated_claim
from .receipts_candidates import SAVINGS_REVISION, SAVINGS_SOURCE_SHA256, _savings_input


def _fingerprint(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def _source_vc_bundle(row, index, archive):
    """Keep the regenerated VC and select its original proof and dependencies."""
    claim = row["input"]
    key = row["program"], row["obligation"]
    if (key != (index["program"], index["obligation"]) or claim["name"] != key[1]
            or _fingerprint(claim) != index["regenerated_input_sha256"]):
        raise ValueError("source VC differs from frozen inventory")
    if claim["custom_axioms"] or archive["custom_axioms"]:
        raise ValueError("source VC replay requires an axiom-free input")

    functions = {entry["id"]: entry for entry in archive["functions"]}
    lemma_table = {entry["id"]: entry for entry in archive["lemmas"]}
    evidence = next(
        item["proof"] for program in archive["programs"]
        if functions[program["function"]]["name"] == key[0]
        for item in program["obligations"] if item["id"] == key[1]
    )
    if _fingerprint(evidence) != index["frozen_proof_sha256"]:
        raise ValueError("obligation evidence differs from frozen inventory")

    original_ids = {entry["name"]: id_ for id_, entry in functions.items()}
    source_functions = claim.get("functions", [])
    renaming = {original_ids[entry["name"]]: entry["id"] for entry in source_functions}
    source_ids = set(renaming.values())
    used = source_ids.copy()
    for id_ in functions.keys() - renaming.keys():
        fresh = f"evidence.{id_}"
        while fresh in used:
            fresh += "."
        renaming[id_] = fresh
        used.add(fresh)

    needed_functions = set()
    needed_lemmas = set()

    def rewrite(value):
        if isinstance(value, list):
            return [rewrite(item) for item in value]
        if not isinstance(value, dict):
            return value
        output = {key: rewrite(item) for key, item in value.items()}
        tag = value.get("tag")
        if tag in {"app", "recursor_base", "recursor_step"}:
            id_ = value["id"]
            if id_ not in needed_functions:
                needed_functions.add(id_)
                rewrite(functions[id_])
            output["id"] = renaming[id_]
        elif tag == "theorem_ref":
            id_ = value["id"]
            if id_ not in needed_lemmas:
                needed_lemmas.add(id_)
                rewrite(lemma_table[id_])
        return output

    for entry in source_functions:
        original = original_ids[entry["name"]]
        if {**rewrite(functions[original]), "id": entry["id"]} != entry:
            raise ValueError("source function differs from frozen environment")
    from .program_evidence import _used_evidence

    proof = rewrite(_used_evidence(evidence))
    dependencies = [
        {**rewrite(entry), "id": renaming[id_]}
        for id_, entry in functions.items() if id_ in needed_functions and renaming[id_] not in source_ids
    ]
    lemmas = [rewrite(entry) for id_, entry in lemma_table.items() if id_ in needed_lemmas]
    # The original declaration order is topological across both sources.
    selected = {entry["id"]: entry for entry in [*source_functions, *dependencies]}
    # Keep the archive's topological order after substituting regenerated IDs.
    ordered = [selected[renaming[id_]] for id_ in functions if renaming[id_] in selected]
    return {**claim, "functions": ordered, "lemmas": lemmas, "proof": proof}


def _replay_source_vc(row, index, archive, *, checker, cwd, artifact=None):
    from .program_evidence import _program_translator

    bundle = _source_vc_bundle(row, index, archive)
    source_ref = (
        f"logos/{SAVINGS_REVISION}/tests/fixtures/source_binding/counting.py#{SAVINGS_SOURCE_SHA256}"
        f"/{row['program']}/{row['obligation']}/{index['regenerated_input_sha256']}"
    )
    expected = _program_translator().translate(bundle, program_ref=source_ref)
    return _check_regenerated_claim(
        expected, expected if artifact is None else artifact, checker=checker, cwd=cwd,
    )


_PANEL_SOURCE_SHA256 = "5926fa0ef2d7961d5502e4b1d34a2ee6bce312f057fd1db595fea97aa8794559"


def _validated_savings_archive(source, proof):
    return json.loads(_savings_input(source, proof).proof)


def _replay_panel_lemma(source, proof, claim, index, *, checker, cwd, artifact=None):
    from .program_evidence import _program_translator

    if sha256(source.read_bytes()).hexdigest() != _PANEL_SOURCE_SHA256:
        raise ValueError("panel source differs from frozen revision")
    raw = proof.read_bytes()
    digest = sha256(raw).hexdigest()
    if digest != index["regenerated_artifact_sha256"]:
        raise ValueError("panel evidence differs from frozen inventory")
    evidence = json.loads(raw)
    if evidence["custom_axioms"] or "programs" in evidence:
        raise ValueError("expected an axiom-free panel lemma")
    evidence_scope = {key: value for key, value in evidence.items() if key != "proof"}
    if claim["lemmas"] or claim["name"] != index["proof"] or {**evidence_scope, "lemmas": []} != claim:
        raise ValueError("panel claim or environment differs from regenerated source")
    source_ref = (
        f"logos/{SAVINGS_REVISION}/logos/_panel_count.py#{_PANEL_SOURCE_SHA256}"
        f"/{claim['name']}/{digest}"
    )
    from .program_evidence import _used_evidence

    bundle = {**claim, "lemmas": evidence["lemmas"], "proof": _used_evidence(evidence["proof"])}
    expected = _program_translator().translate(bundle, program_ref=source_ref)
    return _check_regenerated_claim(
        expected, expected if artifact is None else artifact, checker=checker, cwd=cwd,
    )
