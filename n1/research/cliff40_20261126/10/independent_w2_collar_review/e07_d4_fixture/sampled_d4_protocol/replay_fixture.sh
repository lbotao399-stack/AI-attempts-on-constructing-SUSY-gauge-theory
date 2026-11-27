#!/bin/bash
set -euo pipefail
# Argument: a local clone of the project holding the frozen native commit.
UP=$(cd "$1" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
PY="${PYTHON:-python3}"
W=$(mktemp -d /tmp/e07-d4-replay.XXXXXX)
echo "$W"
cd "$W"
mkdir legacy patched
PIN=9862aa2a5fe6493ebf35960501100dab6570dc5f
PATH_IN=n1/research/october_ym_majorana_20261124/wilson/ward_ensemble
while read -r file blob; do
  git -C "$UP" show "$PIN:$PATH_IN/$file" > "legacy/$file"
  test "$(git hash-object "legacy/$file")" = "$blob"
  cp "legacy/$file" "patched/$file"
done <<'BLOBS'
bounded_ward.py 9f92fab3a5e4dc8cb41a6565f34c4aeb992014d4
hermitian.py d0b2963fd68bd8ef1f53fb93ecd7ced9dcb2bfa7
markov.py 61240a41e085a9cad07b94109caab1074a8485bf
ward_sample.py 6ba66af49d6d1b7c92b030c2ca137bc2cb092a71
wilson_gauge.py 0ac42690945dd6bbf5146ef2114547ef09c5673b
BLOBS
(cd patched; patch -s -p1 < "$HERE/E07_D4_CAPTURE.patch")
cp "$HERE/test_protocol.py" .
export OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 MKL_NUM_THREADS=2 NUMEXPR_NUM_THREADS=2
"$PY" -W error -B test_protocol.py
