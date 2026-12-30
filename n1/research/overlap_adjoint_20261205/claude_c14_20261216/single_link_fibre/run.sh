#!/bin/bash
# usage: bash run.sh OUTFILE ARGS...   (runs sl.py from this directory, records peak memory)
cd "$(dirname "$0")"
out=$1; shift
/usr/bin/time -l python3 -I -B sl.py "$@" > "$out" 2> "${out%.out}.time"
grep "maximum resident" "${out%.out}.time"
