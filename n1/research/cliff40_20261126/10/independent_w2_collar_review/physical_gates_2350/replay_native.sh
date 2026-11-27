set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
root="$(cd .. && pwd)"
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
mkdir "$stage"/{b08,e07}
for f in aggregate.json request.json pair.json aggregate.py; do ln -s "$here/b08_two/$f" "$stage/b08/"; done
for f in ising_interval.py directed.json; do ln -s "$root/physical_gates_2342/b08_directed/$f" "$stage/b08/"; done
cp b08_two/check.py "$stage/b08/native_base.py"; cp b08_projective/{criterion.py,check.py} "$stage/b08/"
"${PYTHON:-python3}" -B -W error "$stage/b08/check.py"
if [[ $# == 2 ]]; then
  for p in "$root"/physical_gates_2325/e07_hilo/e07_* "$root"/physical_gates_2342/e07_tiled/base/*; do ln -s "$p" "$stage/e07/"; done
  ln -s "$root/physical_gates_2342/e07_tiled" "$stage/e07/e07_tiled_rcm_residual"
  ln -s "$here"/e07_{raw_coefficient_intervals,seekable_Ds_arena} "$stage/e07/"
  export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2
  "${PYTHON:-python3}" -B -W error e07_seekable_Ds_arena/check.py "$stage/e07" "$root/physical_gates_2325/e07_hilo/native" "$1" "$2"
fi
