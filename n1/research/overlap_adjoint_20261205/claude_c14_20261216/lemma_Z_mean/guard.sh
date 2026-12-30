#!/bin/bash
# usage: guard.sh OUTPREFIX script.py args...   (ulimit -v is rejected by macOS setrlimit; RSS watchdog instead: kill at 900 MB RSS or 115 s)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
out=$1; shift
ulimit -v 1500000 2>/dev/null
/usr/bin/time -l python3 -I -B -W ignore "$@" > $out.out 2> $out.err &
TP=$!; sleep 0.2; PY=$(pgrep -P $TP python3 | head -1); [ -z "$PY" ] && PY=$(pgrep -P $TP | head -1)
peak=0; t=0
while kill -0 $TP 2>/dev/null; do
  R=$(ps -o rss= -p $PY 2>/dev/null | tr -d ' '); [ -z "$R" ] && break
  [ "$R" -gt "$peak" ] && peak=$R
  if [ "$R" -gt 900000 ]; then kill $PY; echo "GUARD: killed pid $PY at RSS ${R} kB" >> $out.err; break; fi
  if [ $t -gt 575 ]; then kill $PY; echo "GUARD: killed pid $PY at 115 s" >> $out.err; break; fi
  sleep 0.2; t=$((t+1))
done
wait $TP 2>/dev/null
echo "GUARD: peak sampled RSS ${peak} kB" >> $out.err
