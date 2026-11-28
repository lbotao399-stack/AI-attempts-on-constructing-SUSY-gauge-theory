set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
for j in "$@"; do $HOME/miniconda3/bin/python -u -W error e07_quiet_k_full_poly.py /tmp/susy-near-zero-archive.FvCEaK "$j" > "e07_quiet_k_full_poly_$j.txt" 2>&1; done
