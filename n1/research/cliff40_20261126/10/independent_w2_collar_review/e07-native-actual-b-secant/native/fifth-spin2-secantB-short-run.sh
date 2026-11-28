#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
P=${PYTHON:-python3}
tier=$1; shift
for idx in "$@";do
 T=fifth-spin2-secantB-short-t$tier-q$idx
 Q28_TIER=$tier Q28_INDEX=$idx "$P" -B -W error fifth-spin2-secantB-short-native.py 0 42 --control > "$T.jsonl" 2> "$T.log"
done
