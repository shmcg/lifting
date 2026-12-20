#!/usr/bin/env bash
# Run at the root of the extracted project. Optional arguments are Lake global options.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake "$@" build
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake "$@" env lean Audit.lean | tee "$log"
expected=$(grep -c '^#print axioms RR\.' Audit.lean)
awk -v expected="$expected" '
  /depends on axioms/ {
    n++
    if ($0 !~ /depends on axioms: \[propext, Classical.choice, Quot.sound\]$/) bad=1
  }
  END {
    if (expected == 0 || n != expected || bad) exit 1
    print n, "axiom checks passed."
  }
' "$log"
lake "$@" env leanchecker -v RR
printf '%s\n' "Kernel replay passed."
