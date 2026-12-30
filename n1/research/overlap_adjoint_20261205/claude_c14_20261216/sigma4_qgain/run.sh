#!/bin/bash
# sequential runs through guard_v2.sh (one process at a time); seeds as w_prime/run.sh@4af8ad0
cd "$(dirname "$0")"
T=0.3,0.4,0.5,0.6,0.7
export PROPL=1
./guard_v2.sh s_free30 s4.py 30 3,5 1 free 0 1 $T
./guard_v2.sh s_perim2_30 s4.py 30 3,5 5 perim 0.2 1 $T
./guard_v2.sh s_area3_30 s4.py 30 3,5 6 area 0.3 1 $T
./guard_v2.sh s_smooth3_30 s4.py 30 3,5 7 smooth 0.3 1 $T
./guard_v2.sh s_flux2_30 s4.py 30 3,5 7 flux 2 1 $T
./guard_v2.sh s_ir3_30 s4.py 30 3,5 8 intra_rand 1.0 1 $T
export PROPL=0
./guard_v2.sh s_free35 s4.py 35 5,7 1 free 0 1 $T
./guard_v2.sh s_perim2_35 s4.py 35 5,7 5 perim 0.2 1 $T
./guard_v2.sh s_area3_35 s4.py 35 5,7 6 area 0.3 1 $T
./guard_v2.sh s_smooth3_35 s4.py 35 5,7 7 smooth 0.3 1 $T
./guard_v2.sh s_flux2_35 s4.py 35 5,7 7 flux 2 1 $T
./guard_v2.sh s_ir7_35 s4.py 35 7,5 11 intra_rand 1.0 1 $T
