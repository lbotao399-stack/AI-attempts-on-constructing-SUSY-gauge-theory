#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
P=${PYTHON:-python3}
lane=$1; test "$lane" = 0 -o "$lane" = 1
for ((i=lane;i<28;i+=2));do
 t=$((i/7));q=$((i%7))
 T=fifth-spin2-secantB-short-t$t-q$q
 if [ -s "$T.jsonl" ] && "$P" -B -W error - "$T.jsonl" <<'PY'
from pathlib import Path
import sys,json
a=[json.loads(z)for z in Path(sys.argv[1]).read_text().splitlines()]
s=a.pop()
assert [z['row']for z in a]==list(range(42))
assert s['status']=='NATIVE_ACTUAL_SHORT_DISK_42_W_RAW_Q' and s['geometries']==39312 and s['control']
PY
 then echo "ALREADY_SEALED $t:$q";continue; fi
 echo "START $(date -u +%FT%TZ) $t:$q"
 Q28_TIER=$t Q28_INDEX=$q "$P" -B -W error fifth-spin2-secantB-short-native.py 0 42 --control > "$T.part.jsonl" 2> "$T.log"
 mv "$T.part.jsonl" "$T.jsonl"
 echo "SEALED $(date -u +%FT%TZ) $t:$q"
done
