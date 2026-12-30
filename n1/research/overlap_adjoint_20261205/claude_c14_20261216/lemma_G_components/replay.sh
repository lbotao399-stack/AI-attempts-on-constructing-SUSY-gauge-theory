#!/bin/sh
# Replays the listed runs into replay/ and compares with the originals after deleting the [t=...] timing fields.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd "$(dirname "$0")"; mkdir -p replay
r() { o=$1; shift; python3 -I -B "$@" > replay/$o.out 2>/dev/null
  if diff <(sed 's/\[t=[0-9.]*s\]//' $o.out) <(sed 's/\[t=[0-9.]*s\]//' replay/$o.out) > /dev/null; then echo "$o identical"; else echo "$o DIFFERS"; fi; }
r flow2d_N12_n2 lg_flow.py 2d 12 2 1e-3 1 0.05 3000 15
r path_6622_n1 lg_path.py 6,6,2,2 1
r flow2d_N12_n1 lg_flow.py 2d 12 1 1e-3 1 0.05 3000 15
r flow4d_12_12_2_2_n1_m1 lg_flow.py 4dflux 12,12,2,2 1 1e-3 1 0.05 400 m1
r flow4d_rand_L4 lg_flow.py 4d 4 0.05 3 1,2,3,4,5,6,7,8,9,10,11,12 0.01 2
