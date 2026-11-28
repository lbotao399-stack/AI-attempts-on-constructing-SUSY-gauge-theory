#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
P="${PYTHON:-python3}"
for k in "$@"; do
 T=fifth-spin2-outer-q28-tier3-q$k
 Q28_INDEX=$k "$P" -B -W error fifth-spin2-outer-q28-native.py 0 112 --control > "$T-native.jsonl" 2> "$T-native.log"
 "$P" -B -W error fifth-spin2-high95-merge.py "$T-native.jsonl" > "$T-final.json"
done
