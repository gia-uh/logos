#!/usr/bin/env bash
# Replay the positive and negative v2 fixtures using an installed checker.
set -euo pipefail

checker=$(realpath "$1")
fixtures=$(realpath "$(dirname "$0")/../tests/fixtures/foundation")
neutral=$(mktemp -d)
trap 'rmdir "$neutral"' EXIT
cd "$neutral"

for name in dependent-identity equality-transport changing-index unreachable; do
    artifact="$fixtures/$name.json"
    actual=$("$checker" check --json --strict "$artifact")
    jq -e --slurpfile artifact "$artifact" '
        $artifact[0] as $submitted |
        .protocol_version == 2 and .status == "verified" and .assumptions == [] and
        .format == $submitted.format and .foundation == $submitted.foundation and
        .target == $submitted.target and
        .type == ($submitted.declarations[] | select(.id == $submitted.target) | .type)
    ' <<< "$actual"
done

status=0
output=$("$checker" inspect --json --strict "$fixtures/conditional.json") || status=$?
test "$status" -eq 3
jq -e '.status == "policy_denied" and [.assumptions[].id] == ["assumed_nat"]' <<< "$output"

for name in bad-universe bad-positivity; do
    status=0
    output=$("$checker" check --json --strict "$fixtures/$name.json" 2>&1) || status=$?
    test "$status" -eq 1
    jq -e '.protocol_version == 2 and .status == "error"' <<< "$output"
done
printf '7 installed native fixture outcomes matched\n'
