#!/bin/bash
# sequential runs through guard_v2.sh (one process at a time)
cd "$(dirname "$0")"
T=0.3,0.4,0.5,0.6,0.7
./guard_v2.sh r_free30 wl.py 30 3,5 1 free 0 1 $T
./guard_v2.sh r_perim30a wl.py 30 3,5 4 perim 0.06 2 $T
./guard_v2.sh r_perim30b wl.py 30 3,5 5 perim 0.2 2 $T
./guard_v2.sh r_area30 wl.py 30 3,5 5 area 0.1 2 $T
./guard_v2.sh r_area30b wl.py 30 3,5 6 area 0.3 2 $T
./guard_v2.sh r_smooth30 wl.py 30 3,5 6 smooth 0.1 2 $T
./guard_v2.sh r_smooth30b wl.py 30 3,5 7 smooth 0.3 2 $T
./guard_v2.sh r_ir3_30 wl.py 30 3,5 8 intra_rand 1.0 2 $T
./guard_v2.sh r_ir5_30 wl.py 30 5,3 10 intra_rand 1.0 2 $T
./guard_v2.sh r_flux30 wl.py 30 3,5 7 flux 2 1 $T
