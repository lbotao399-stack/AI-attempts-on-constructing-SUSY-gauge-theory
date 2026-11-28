#!/bin/bash
set -eu
D=ifleft-right-p1seg
clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off "$D/scan.cpp" -o "$D/scan"
for width in 1024 512 256; do
  for side in 0 1; do
    "$D/scan" ifleft74-cycle5/product/a145.csv ifleft74-loop2/product/den.txt "$width" "$side"
  done
done > "$D/scan.csv"
python3 "$D/check.py" > "$D/receipt.json"
