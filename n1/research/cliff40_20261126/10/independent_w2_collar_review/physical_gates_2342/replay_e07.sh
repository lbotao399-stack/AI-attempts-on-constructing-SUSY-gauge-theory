set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
prior="$(cd ../physical_gates_2325/e07_hilo && pwd)"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for p in "$prior"/e07_*; do ln -s "$p" "$work/"; done
ln -s "$here"/e07_tiled/base/* "$work/"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2
"${PYTHON:-python3}" -B -W error e07_tiled/check.py "$work" "$prior/native"
