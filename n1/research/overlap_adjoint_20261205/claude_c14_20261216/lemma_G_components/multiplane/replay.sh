#!/bin/bash
# Replays the listed runs into replay/ and compares with the originals after deleting the [t=...] timing fields.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd "$(dirname "$0")"; mkdir -p replay
r() { o=$1; shift; python3 -I -B "$@" > replay/$o.out 2>/dev/null
  if diff <(sed 's/\[t=[0-9.]*s\]//' $o.out) <(sed 's/\[t=[0-9.]*s\]//' replay/$o.out) > /dev/null; then echo "$o identical"; else echo "$o DIFFERS"; fi; }
r pb_4442_slant lg2.py pb 4,4,4,2 1,0,1,0 0,1,1,0 128 0,1,2,3,4,5,6,7,8
r pb_28281_slant lg2.py pb 28,28,28,1 1,0,1,0 0,1,1,0 8
r ab_4444_m12m34 lg2.py ab 4,4,4,4 1,0,0,0,0,1 none
r nv_4442 lg2.py nv 4,4,4,2 1 1
r tw_4442_c3 lg2.py tw 4,4,4,2 0,0,1,0 0.05 1
r lb_28281 lg2.py lb 28,28,28,1 1,0,1,0 0,1,1,0 8 1.5707963267948966
