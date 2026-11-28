#!/bin/bash
set -eu
D=ifnative-separator
clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off "$D/solve.cpp" -o "$D/solve"
for n in 145 151; do
  f=native48_orbit_shell_sixth_4ax_input_${n}.txt
  for a in 200000 -200000; do for b in 4 -4; do
    "$D/solve" "$f" 9999999999/10000000001 0 0 "$a/10000000001" 3/5 0 0 "$b/5"
  done; done
  "$D/solve" "$f" 9999999999/10000000001 0 0 200000/10000000001 3/5 0 4/5 0
done > "$D/raw.csv"
python3 "$D/check.py" > "$D/receipt.json"
