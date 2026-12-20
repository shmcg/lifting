#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ ! -e lake-manifest.json ]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
fi
if [ "${1:-}" != "--cached" ]; then
  # Download only the transitive imports of this project.
  imports=$(awk '$1 == "import" && $2 ~ /^Mathlib[.]/ {print $2}' PCProof/*.lean | sort -u)
  lake exe cache get $imports
fi
lake build
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean Audit.lean | tee "$out"
# Compare declaration names and transitive axiom dependencies.
diff -u <(grep 'depends on axioms' audit.txt) <(grep 'depends on axioms' "$out")
