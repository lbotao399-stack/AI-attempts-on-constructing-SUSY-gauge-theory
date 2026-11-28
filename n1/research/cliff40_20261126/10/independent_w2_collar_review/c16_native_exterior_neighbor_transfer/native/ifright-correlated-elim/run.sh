#!/bin/bash
set -eu
D=ifright-correlated-elim
clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off "$D/solve.cpp" -o "$D/solve"
for n in 145 151; do
  f=native48_orbit_shell_sixth_4ax_input_${n}.txt
  for a in 2000 -2000; do for b in 2000 -2000; do
    "$D/solve" "$f" 999999/1000001 0 0 "$a/1000001" 999999/1000001 0 0 "$b/1000001"
  done; done
  "$D/solve" "$f" 999999/1000001 0 0 2000/1000001 999999/1000001 0 2000/1000001 0
done > "$D/raw.csv"
python3 "$D/check.py" > "$D/receipt.json"
