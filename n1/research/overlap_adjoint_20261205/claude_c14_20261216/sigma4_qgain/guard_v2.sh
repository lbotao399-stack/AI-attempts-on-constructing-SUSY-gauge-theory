#!/bin/bash
# copy of c14/Z/guard.sh with WALL-clock limit: kill at 900 MB RSS or 115 s wall (date-based)
# usage: guard.sh OUTPREFIX script.py args...
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
out=$1; shift
t0=$(date +%s)
/usr/bin/time -l python3 -I -B -W ignore "$@" > $out.out 2> $out.err &
TP=$!; sleep 0.2; PY=$(pgrep -P $TP python3 | head -1); [ -z "$PY" ] && PY=$(pgrep -P $TP | head -1)
peak=0
while kill -0 $TP 2>/dev/null; do
  R=$(ps -o rss= -p $PY 2>/dev/null | tr -d ' '); [ -z "$R" ] && break
  [ "$R" -gt "$peak" ] && peak=$R
  if [ "$R" -gt 700000 ]; then kill -9 $PY; echo "GUARD: killed pid $PY at RSS ${R} kB" >> $out.err; break; fi
  now=$(date +%s)
  if [ $((now-t0)) -ge 115 ]; then kill $PY; echo "GUARD: killed pid $PY at wall $((now-t0)) s" >> $out.err; break; fi
  sleep 0.1
done
wait $TP 2>/dev/null
echo "GUARD: peak sampled RSS ${peak} kB, wall $(( $(date +%s)-t0 )) s" >> $out.err
