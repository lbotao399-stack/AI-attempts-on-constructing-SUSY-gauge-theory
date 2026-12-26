#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
echo "Lean outputs in $tmp"
export OPENBLAS_NUM_THREADS=1
python3 -I -B -W error verify_base.py
python3 -I -B -c 'import sys, numpy, scipy, sympy; print(sys.version,numpy.__version__,scipy.__version__,sympy.__version__)'
lean --version
lean -o "$tmp/Resonance.olean" Resonance.lean
python3 -I -B -W error check_cuts.py
python3 -I -B -W error check_resonance.py
cd ..
lean -o "$tmp/OppositeWeyl.olean" OppositeWeyl.lean
lean -o "$tmp/Quartet.olean" Quartet.lean
python3 -I -B -W error check.py
python3 -I -B -W error check_quartet.py
cd independent_rows
lean -o "$tmp/MixedRows.olean" MixedRows.lean
python3 -I -B -W error check_mixed_rows.py
python3 -I -B -W error check_full_ap.py
cd ../../overlap_adjoint_20261205
for script in check_overlap_{window_border_dec25,running_witness_dec25,order_dec26,field_equations_dec26,marked_identity_dec26,complete_breaking_dec26,breaking_normalization_dec26}.py
do
    echo "$script"
    python3 -I -B -W error "$script"
done
echo "PASS all replay commands"
