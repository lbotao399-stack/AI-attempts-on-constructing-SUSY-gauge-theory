#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
P=${PYTHON:-python3}
tier=$1; shift
for n in "$@";do
 T=fifth-spin2-secantB-t$tier-q$n
 Q28_TIER=$tier Q28_INDEX=$n "$P" -B -W error fifth-spin2-secantB-native.py 0 112 --control > "$T-raw.jsonl" 2> "$T.log"
 "$P" -B -W error fifth-spin2-secantB-merge-row.py "$T-raw.jsonl" > "$T-final.json"
done
