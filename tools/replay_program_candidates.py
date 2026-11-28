"""Replay the frozen program candidates using the installed Logos package."""
import argparse
import json
from pathlib import Path

from logos.foundation_v2.program_candidates import (
    _replay_panel_lemma,
    _replay_source_vc,
    _validated_savings_archive,
)
from logos.foundation_v2.receipts import _ObligationReplayError
from logos.foundation_v2.translate import TranslationError


def _read(path):
    return json.loads(path.read_bytes())


def _record(replay, kind, name, input_hash, destination):
    row = {"kind": kind, "name": name, "input_sha256": input_hash}
    try:
        checked = replay()
    except TranslationError as error:
        row.update(status="translation_blocked", detail=str(error))
    except _ObligationReplayError as error:
        row.update(status="native_rejected", detail=str(error))
    else:
        filename = name.replace("/", "--")
        (destination / f"{filename}.logos").write_bytes(checked.artifact)
        (destination / f"{filename}.judgment.json").write_bytes(checked.judgment_json + b"\n")
        row.update(status="verified", normal_exit=0, strict_exit=0, assumptions=[],
                   artifact_sha256=checked.artifact_sha256)
    print(json.dumps(row), flush=True)


def _main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", required=True, type=Path)
    parser.add_argument("--inventory", required=True, type=Path)
    parser.add_argument("--savings-source", required=True, type=Path)
    parser.add_argument("--savings-proof", required=True, type=Path)
    parser.add_argument("--savings-inputs", required=True, type=Path)
    parser.add_argument("--panel-source", required=True, type=Path)
    parser.add_argument("--panel-inputs", required=True, type=Path)
    parser.add_argument("--panel-proofs", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    options = {"checker": args.checker, "cwd": args.output}
    archive = _validated_savings_archive(args.savings_source, args.savings_proof)
    inventory = _read(args.inventory)
    for row, index in zip(_read(args.savings_inputs), inventory["rows"], strict=True):
        _record(lambda: _replay_source_vc(row, index, archive, **options), "savings",
                f"{row['program']}/{row['obligation']}", index["regenerated_input_sha256"], args.output)
    panel = {row["name"]: row for row in _read(args.panel_inputs)}
    for index in inventory["completed_panel_inputs"]:
        name = index["proof"]
        proof = args.panel_proofs / f"{name}.logos"
        _record(lambda: _replay_panel_lemma(args.panel_source, proof, panel[name], index, **options),
                "panel", name, index["regenerated_artifact_sha256"], args.output)


if __name__ == "__main__":
    _main()
