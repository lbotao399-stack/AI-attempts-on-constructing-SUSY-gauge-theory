#!/bin/bash
# replays selected runs into replay/ and diffs against the stored outputs, ignoring [t=...] timings
cd "$(dirname "$0")"; mkdir -p replay
while read -r scr o args; do
  [ -z "$scr" ] && continue
  OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -I -B $scr $args > replay/$o
  if diff <(sed 's/\[t=[0-9.]*s\]//g' $o) <(sed 's/\[t=[0-9.]*s\]//g' replay/$o) > /dev/null; then echo "$o identical"; else echo "$o DIFFERS"; fi
done < "${1:-replay.list}"
