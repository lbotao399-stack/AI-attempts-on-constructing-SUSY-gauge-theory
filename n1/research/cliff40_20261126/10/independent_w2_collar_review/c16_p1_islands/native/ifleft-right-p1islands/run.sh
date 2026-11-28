#!/bin/bash
set -eu
D=ifleft-right-p1islands
clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off "$D/scan.cpp" -o "$D/scan"
one() {
  local a=$1 b=$2 d=$3
  for side in 0 1; do
    "$D/scan" ifleft74-cycle5/product/a145.csv ifleft74-loop2/product/den.txt "$d" "$side" "$a" "$b"
  done
}
{
 one 1 2 256
 one 3 4 256
 one 3 4 128
} > "$D/scan.csv"
python3 "$D/check.py" > "$D/receipt.json"
