#!/bin/bash
# sequential runs through guard_v2.sh (one process at a time)
cd "$(dirname "$0")"
T=0.3,0.4,0.5,0.6,0.7; T2=0.5,0.6,0.7,0.8
for N in 30; do LL=3,5
./guard_v2.sh w_free$N wp.py $N $LL 1 free 0 1 $T
./guard_v2.sh w_perim06_$N wp.py $N $LL 4 perim 0.06 1 $T
./guard_v2.sh w_perim2_$N wp.py $N $LL 5 perim 0.2 1 $T
./guard_v2.sh w_area3_$N wp.py $N $LL 6 area 0.3 1 $T
./guard_v2.sh w_smooth3_$N wp.py $N $LL 7 smooth 0.3 1 $T
./guard_v2.sh w_flux2_$N wp.py $N $LL 7 flux 2 1 $T
./guard_v2.sh w_ir3_$N wp.py $N 3,5 8 intra_rand 1.0 1 $T
./guard_v2.sh w_ir5_$N wp.py $N 5,3 10 intra_rand 1.0 1 $T
done
for N in 35; do LL=5,7
./guard_v2.sh w_free$N wp.py $N $LL 1 free 0 1 $T
./guard_v2.sh w_perim2_$N wp.py $N $LL 5 perim 0.2 1 $T
./guard_v2.sh w_area3_$N wp.py $N $LL 6 area 0.3 1 $T
./guard_v2.sh w_smooth3_$N wp.py $N $LL 7 smooth 0.3 1 $T
./guard_v2.sh w_flux2_$N wp.py $N $LL 7 flux 2 1 $T
./guard_v2.sh w_ir5_$N wp.py $N 5,7 10 intra_rand 1.0 1 $T
./guard_v2.sh w_ir7_$N wp.py $N 7,5 11 intra_rand 1.0 1 $T
done
N=21; LL=3,7
./guard_v2.sh w_free$N wp.py $N $LL 1 free 0 1 $T2
./guard_v2.sh w_perim2_$N wp.py $N $LL 5 perim 0.2 1 $T2
./guard_v2.sh w_area3_$N wp.py $N $LL 6 area 0.3 1 $T2
./guard_v2.sh w_ir7_$N wp.py $N 7,3 11 intra_rand 1.0 1 $T2
