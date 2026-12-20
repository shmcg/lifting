#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Recheck one module per process, keeping peak memory small.
if [ "${1:-}" != "--in-lake" ]; then
  exec lake env bash ./replay.sh --in-lake
fi
export LEAN_NUM_THREADS=1
for source in PCProof/*.lean; do
  module=${source%.lean}
  leanchecker -v "${module//\//.}"
done
