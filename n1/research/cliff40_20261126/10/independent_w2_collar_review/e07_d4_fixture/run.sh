#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
PY="${PYTHON:-$HOME/miniconda3/bin/python}"
test "$(sysctl -n hw.memsize)" -ge 8589934592 || { echo "Need at least 8 GiB RAM"; exit 12; }
df -k /tmp | tail -1
"$PY" -B -c 'import numpy as n, scipy; from scipy.linalg.lapack import get_lapack_funcs; assert all(f.typecode=="z" for f in get_lapack_funcs(("hetrf","hetrs"),(n.zeros((2,2),complex),))); print("PRECHECK",n.__version__,scipy.__version__)'
shas=(d0b2963fd68bd8ef1f53fb93ecd7ced9dcb2bfa7 0ac42690945dd6bbf5146ef2114547ef09c5673b 6ba66af49d6d1b7c92b030c2ca137bc2cb092a71)
src=(hermitian.py wilson_gauge.py ward_sample.py)
for i in 0 1 2; do
 test "$(git hash-object "${src[i]}")" = "${shas[i]}"
done
if [[ "${1:-}" == --preflight-only ]]; then exit 0; fi
export OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2
"$PY" -B e07_d4_fixture.py
