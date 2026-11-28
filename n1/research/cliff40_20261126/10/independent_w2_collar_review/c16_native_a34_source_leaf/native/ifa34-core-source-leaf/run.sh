#!/bin/bash
set -eu
D=ifa34-core-source-leaf
clang++ -I . -std=c++17 -O3 -ffp-contract=off -fno-fast-math "$D/solve.cpp" -o "$D/solve"
for n in 145 151; do
 f=native48_orbit_shell_sixth_4ax_input_${n}.txt
 for d in 1 -1; do "$D/solve" "$f" 3/5 4/5 0 0 5/13 0 12/13 0 "$d" 0 0; done
 "$D/solve" "$f" 3/5 4/5 0 0 5/13 0 12/13 0 0 0 1
done > "$D/raw.csv"
python3 "$D/check.py" > "$D/receipt.json"
