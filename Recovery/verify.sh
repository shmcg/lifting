#!/bin/sh
# Run after fetching the pinned dependencies. See README.md.
set -eu
cd "$(dirname "$0")"
lake build
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean CheckArbitrary.lean > "$out"
cat "$out"
diff -u axiom-audit.txt "$out"
lake env lean CheckBalanced.lean > "$out"
diff -u balanced-audit.txt "$out"
lake env lean CheckSparse.lean > "$out"
cat "$out"
diff -u sparse-audit.txt "$out"
lake env lean CheckSampling.lean > "$out"
cat "$out"
diff -u sampling-audit.txt "$out"
lake env lean -DwarningAsError=true CheckStrengthening.lean > "$out"
cat "$out"
diff -u strengthening-audit.txt "$out"
lake env lean -DwarningAsError=true CheckAnalytic.lean > "$out"
cat "$out"
diff -u analytic-audit.txt "$out"
lake env lean --run Replay.lean
