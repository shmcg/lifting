#!/bin/sh
# Run after fetching the pinned dependencies. See README.md.
set -eu
cd "$(dirname "$0")/.."
lake build Lifting.Balanced Lifting.Arbitrary Lifting.Sparse Lifting.Sampling Lifting.Strengthening
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean Recovery/CheckArbitrary.lean > "$out"
cat "$out"
diff -u Recovery/axiom-audit.txt "$out"
lake env lean Recovery/CheckBalanced.lean > "$out"
diff -u Recovery/balanced-audit.txt "$out"
lake env lean Recovery/CheckSparse.lean > "$out"
cat "$out"
diff -u Recovery/sparse-audit.txt "$out"
lake env lean Recovery/CheckSampling.lean > "$out"
cat "$out"
diff -u Recovery/sampling-audit.txt "$out"
lake env lean -DwarningAsError=true Recovery/CheckStrengthening.lean > "$out"
cat "$out"
diff -u Recovery/strengthening-audit.txt "$out"
lake env lean --run Recovery/Replay.lean
