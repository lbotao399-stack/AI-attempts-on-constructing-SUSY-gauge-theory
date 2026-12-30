#!/bin/bash
cd "$(dirname "$0")"
T=0.3,0.4,0.5,0.6,0.7
./guard_v2.sh r_perim35 wl.py 35 5,7 5 perim 0.2 2 $T
./guard_v2.sh r_area35 wl.py 35 5,7 6 area 0.3 2 $T
./guard_v2.sh r_smooth35 wl.py 35 5,7 7 smooth 0.3 2 $T
./guard_v2.sh r_ir5_35 wl.py 35 5,7 8 intra_rand 1.0 2 $T
./guard_v2.sh r_ir7_35 wl.py 35 7,5 9 intra_rand 1.0 2 $T
./guard_v2.sh r_flux35 wl.py 35 5,7 7 flux 2 1 $T
T2=0.5,0.6,0.7,0.8
./guard_v2.sh r_free21 wl.py 21 3,7 1 free 0 1 $T2
./guard_v2.sh r_perim21 wl.py 21 3,7 5 perim 0.2 2 $T2
./guard_v2.sh r_area21 wl.py 21 3,7 6 area 0.3 2 $T2
./guard_v2.sh r_ir3_21 wl.py 21 3,7 8 intra_rand 1.0 2 $T2
./guard_v2.sh r_ir7_21 wl.py 21 7,3 9 intra_rand 1.0 2 $T2
