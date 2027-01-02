#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$(cd .. && pwd)"
export LEAN_PATH="$R/b7-lane/objects:$R/mathlib/.lake/build/lib/lean"
for d in "$R"/mathlib/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
export LEAN_NUM_THREADS=1
sha256sum "$R/b7-lane/objects/B7ActualOldOriginalPfFirstPairSource432.olean" > input-objects.sha256
sha256sum ActualOldRetainedMarkedPairFactor432.lean >> input-objects.sha256
timeout 600 "$R/toolchain/bin/lean" -j1 --trust=0 -o ActualOldRetainedMarkedPairFactor432.candidate.olean ActualOldRetainedMarkedPairFactor432.lean > ActualOldRetainedMarkedPairFactor432.log 2>&1
! grep -Ei 'error|sorryAx|declaration uses.*sorry|unsolved goals' ActualOldRetainedMarkedPairFactor432.log
mv ActualOldRetainedMarkedPairFactor432.candidate.olean ActualOldRetainedMarkedPairFactor432.olean
sha256sum ActualOldRetainedMarkedPairFactor432.{lean,log,olean}
