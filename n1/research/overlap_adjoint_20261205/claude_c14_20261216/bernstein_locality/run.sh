#!/bin/bash
# usage: bash run.sh SCRIPT OUTFILE ARGS...  (runs from this directory, one thread, records peak memory)
cd "$(dirname "$0")"
scr=$1; out=$2; shift 2
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 /usr/bin/time -l python3 -I -B "$scr" "$@" > "$out" 2> "${out%.out}.time"
grep "maximum resident" "${out%.out}.time"
