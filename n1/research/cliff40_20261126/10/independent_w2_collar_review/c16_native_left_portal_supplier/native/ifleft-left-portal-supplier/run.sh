#!/bin/bash
set -eu
D=ifleft-left-portal-supplier
clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off "$D/solve.cpp" -o "$D/solve"
for n in 145 151; do
  f=native48_orbit_shell_sixth_4ax_input_${n}.txt
  "$D/solve" "$f" 9/41 0 0 40/41 3/5 0 4/5 0
  "$D/solve" "$f" 105/233 0 0 208/233 9/41 0 40/41 0
  "$D/solve" "$f" 9/41 0 0 40/41 3/5 0 0 4/5
done > "$D/raw.csv"
python3 "$D/check.py" > "$D/receipt.json"
