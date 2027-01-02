#!/bin/sh
# Run after fetching the pinned dependencies. See README.md.
set -eu
cd "$(dirname "$0")/.."
lake build Lifting.Balanced Lifting.Arbitrary Lifting.Sparse Lifting.Sampling \
  Lifting.Strengthening Lifting.Quantum Lifting.Revision
out=$(mktemp)
trap 'rm -f "$out"' EXIT

# Compare printed statements as well as their axiom dependencies.
audit() {
  lake env lean -DwarningAsError=true "Recovery/Check$1.lean" > "$out" || {
    cat "$out"
    exit 1
  }
  cat "$out"
  diff -u "Recovery/$2-audit.txt" "$out"
}

audit Arbitrary axiom
audit Balanced balanced
audit Sparse sparse
audit Sampling sampling
audit Strengthening strengthening
audit Quantum quantum
audit Revision revision

lake env lean --run Recovery/Replay.lean > "$out" || { cat "$out"; exit 1; }
cat "$out"
diff -u Recovery/kernel-replay.txt "$out"
