#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
R="$(cd .. && pwd)"
export LEAN_PATH="$R/author-presum-lane/mixed-jets-native/canonical-wick-prior-immutable-deps:$R/author-presum-lane/canonical-physical-native-runs/Jan01-1800-physical7/objects:$R/mathlib/.lake/build/lib/lean"
for d in "$R"/mathlib/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
export LEAN_NUM_THREADS=1
sha256sum ActualOldRawP3Paths432.lean > input-objects.sha256
timeout 200 "$R/toolchain/bin/lean" -j1 --trust=0 -o ActualOldRawP3Paths432.candidate.olean ActualOldRawP3Paths432.lean > ActualOldRawP3Paths432.log 2>&1
! grep -Ei 'error|sorryAx|declaration uses.*sorry|unsolved goals' ActualOldRawP3Paths432.log
mv ActualOldRawP3Paths432.candidate.olean ActualOldRawP3Paths432.olean
sha256sum ActualOldRawP3Paths432.{lean,log,olean}
