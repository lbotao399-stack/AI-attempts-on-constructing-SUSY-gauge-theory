#!/bin/sh
# Runs used in lemma_G_components.md (one process at a time, single thread). Output <name>.out, peak memory <name>.time.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd "$(dirname "$0")"
r() { o=$1; shift; /usr/bin/time -l python3 -I -B "$@" > $o.out 2> $o.time; }
r path_6622_n1 lg_path.py 6,6,2,2 1
r path_6622_n2 lg_path.py 6,6,2,2 2
r flow2d_N12_n1 lg_flow.py 2d 12 1 1e-3 1 0.05 3000 15
r flow2d_N12_n2 lg_flow.py 2d 12 2 1e-3 1 0.05 3000 15
r flow2d_N28_n1 lg_flow.py 2d 28 1 2e-5 1 0.05 2400 0
r flow4d_12_12_2_2_n1 lg_flow.py 4dflux 12,12,2,2 1 1e-3 1 0.05 400
r flow4d_12_12_2_2_n1_m1 lg_flow.py 4dflux 12,12,2,2 1 1e-3 1 0.05 400 m1
r flow4d_rand_L4 lg_flow.py 4d 4 0.05 3 1,2,3,4,5,6,7,8,9,10,11,12 0.01 2
