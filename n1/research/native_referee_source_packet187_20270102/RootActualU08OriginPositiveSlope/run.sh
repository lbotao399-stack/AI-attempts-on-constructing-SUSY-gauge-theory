#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$(cd .. && pwd)"
export LEAN_PATH="$R/b7-lane/objects:$R/mathlib/.lake/build/lib/lean"
for d in "$R"/mathlib/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
export LEAN_NUM_THREADS=1
sha256sum "$R/b7-lane/objects/ActualOldRetainedPositiveMassPair432.olean" > input-objects.sha256
sha256sum "$R/b7-lane/objects/ActualOldCenteredPhysicalRetainedMassJet432.olean" "$R/b7-lane/objects/ActualOldPositiveSlopeKernel432.olean" >> input-objects.sha256
sha256sum ActualOldRetainedOriginPositiveSlope432.lean >> input-objects.sha256
timeout 600 "$R/toolchain/bin/lean" -j1 --trust=0 -o ActualOldRetainedOriginPositiveSlope432.candidate.olean ActualOldRetainedOriginPositiveSlope432.lean > ActualOldRetainedOriginPositiveSlope432.log 2>&1
! grep -Ei 'error|sorryAx|declaration uses.*sorry|unsolved goals' ActualOldRetainedOriginPositiveSlope432.log
mv ActualOldRetainedOriginPositiveSlope432.candidate.olean ActualOldRetainedOriginPositiveSlope432.olean
sha256sum ActualOldRetainedOriginPositiveSlope432.{lean,log,olean}
