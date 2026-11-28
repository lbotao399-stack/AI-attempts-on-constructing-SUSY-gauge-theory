#!/bin/bash
set -eu
D=ifnative-g7-sharp
clang++ -I . -std=c++17 -O3 -ffp-contract=off -fno-fast-math "$D/solve.cpp" -o "$D/solve"
for n in 145 151; do
  "$D/solve" "native48_orbit_shell_sixth_4ax_input_${n}.txt" 9/41 3/5 -3/5 5/13 -9/41 3/5 48/125 16/25 16/25
done > "$D/raw.csv"
python3 "$D/check.py" > "$D/receipt.json"
python3 "$D/compose.py" > "$D/compose.json"
