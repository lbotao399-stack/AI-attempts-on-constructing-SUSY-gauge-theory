#!/bin/sh
# Runs used in lemma_G_multiplane.md (one process at a time, single thread). Output <name>.out, time/memory <name>.time.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd "$(dirname "$0")"
r() { o=$1; shift; /usr/bin/time -l python3 -I -B "$@" > $o.out 2> $o.time; }
r pb_4442_slant lg2.py pb 4,4,4,2 1,0,1,0 0,1,1,0 128 0,1,2,3,4,5,6,7,8
r pb_4442_axis  lg2.py pb 4,4,4,2 1,0,0,0 0,1,1,0 128 0,4,8
r pb_4444_five  lg2.py pb 4,4,4,4 1,0,1,0 0,1,1,1 128 0,1,2,3,4,5,6,7,8
r pb_28281_slant lg2.py pb 28,28,28,1 1,0,1,0 0,1,1,0 8
r lb_28281 lg2.py lb 28,28,28,1 1,0,1,0 0,1,1,0 8 1.5707963267948966
r nv_4442 lg2.py nv 4,4,4,2 1 1
r nv_6662 lg2.py nv 6,6,6,2 1 1
for spec in "1,0,0,0,0,1:none:m12m34" "1,0,0,0,0,1:hol:m12m34_hol" "1,0,0,0,0,-1:none:m12_m34neg" "0,1,0,0,1,0:none:m13m24" "0,0,1,1,0,0:none:m14m23" "2,0,0,0,0,1:none:m12x2_m34" "1,1,1,1,1,1:none:m_all1" "1,1,0,0,1,1:none:rank2_four" "0,1,0,0,0,0:hol:m13_hol"; do
  m=$(echo $spec | cut -d: -f1); s=$(echo $spec | cut -d: -f2); nm=$(echo $spec | cut -d: -f3)
  r ab_4444_$nm lg2.py ab 4,4,4,4 $m $s
done
r tw_4442_c0 lg2.py tw 4,4,4,2 0,0,0,0 0.05 1
r tw_4442_c3 lg2.py tw 4,4,4,2 0,0,1,0 0.05 1
r tw_4442_c4 lg2.py tw 4,4,4,2 0,0,0,1 0.05 1
r tw_4442_c12 lg2.py tw 4,4,4,2 1,1,0,0 0.05 1
