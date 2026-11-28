#!/bin/bash
set -euo pipefail
D=ifleft74-cycle5
py=${PYTHON:-python3}
export VECLIB_MAXIMUM_THREADS=1
"$py" "$D/scout.py"
"$py" "$D/rank.py"
cmp expected_c5/geometry.json "$D/geometry.json"
"$py" "$D/make.py"
flags=(-I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off)
for x in "$D/radial" ifleft74-cycle3/{join,product/mid-join} ifleft74-loop2/product/{run,panel,cross} ifleft74-p1radial/wide ifleft74-p2bivar/run; do
  clang++ "${flags[@]}" "$x.cpp" -framework Accelerate -o "$x"
done
for n in 145 151; do
  f=native48_orbit_shell_sixth_4ax_input_$n.txt
  "$D/radial" "$f" > "$D/all$n.csv"
  grep '^bank' "$D/all$n.csv" > "$D/raw$n.csv"
  ifleft74-cycle3/join "$f" ifleft74/t41.txt "$D/raw$n.csv" 0 1 > "$D/join$n.csv"
done
"$py" "$D/check.py" > "$D/verified.json"
cmp expected_c5/radial.json "$D/verified.json"
bash "$D/product/run.sh"
cmp expected_c5/product.json "$D/product/verified.json"
echo C16_CYCLE5_COLD_MATCH
