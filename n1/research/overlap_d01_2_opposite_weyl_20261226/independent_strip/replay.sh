#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
export LEAN_PATH="$tmp"
export OPENBLAS_NUM_THREADS=1
echo "Build directory $tmp"
python3 -I -B -W error verify_base.py
python3 -I -B -c 'import sys, numpy, scipy, sympy; print(sys.version, numpy.__version__, scipy.__version__, sympy.__version__)'
lean --version
(cd .. && lean -o "$tmp/OppositeWeyl.olean" OppositeWeyl.lean)
lean -o "$tmp/Strip.olean" Strip.lean | tee "$tmp/new.log"
test "$(grep -c 'depends on axioms' "$tmp/new.log")" = 8
if grep -q 'sorryAx' "$tmp/new.log"; then exit 1; fi
python3 -I -B -W error check_prediction.py
python3 -I -B -W error check_axial.py
(cd .. && python3 -I -B -W error check.py)
cd ../../overlap_adjoint_20261205
for script in check_overlap_{window_border_dec25,running_witness_dec25,order_dec26}.py
do
    echo "$script"
    python3 -I -B -W error "$script"
done
echo "PASS all replay commands"
