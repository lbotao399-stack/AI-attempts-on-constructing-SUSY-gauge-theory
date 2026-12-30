#!/bin/sh
# All runs, one process at a time, single thread; outputs *.out, timing/peak memory *.time (/usr/bin/time -l).
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd "$(dirname "$0")"
run() { name=$1; shift; /usr/bin/time -l python3 -I -B lw2d.py "$@" > $name.out 2> $name.time; }
rus() { name=$1; shift; /usr/bin/time -l python3 -I -B ustar.py "$@" > $name.out 2> $name.time; }
run st_L4 stats 4 6000 1 1e-3
run st_L6 stats 6 3000 2 1e-3
run st_L8 stats 8 1300 3 1e-3
run st_L6_w05 stats 6 3000 4 1e-3 0.05
run st_L8_w05 stats 8 1300 5 1e-3 0.05
run ck_L6 check 6 6 1e-3 4 3 8
rus us_L6 6 11 1e-3 1e-1,3e-2,1e-2,3e-3,1e-3,3e-4,1e-4,0
rus us_L8 8 12 1e-3 1e-2,1e-3,1e-4,0
