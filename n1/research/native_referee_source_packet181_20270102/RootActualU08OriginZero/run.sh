#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$(cd .. && pwd)"
export LEAN_PATH="$R/root-u08-actual-unscaled-pair-v2:$R/root-u08-actual-retained-mass-jet-v2:$R/b7-lane/objects:$R/mathlib/.lake/build/lib/lean"
for d in "$R"/mathlib/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
export LEAN_NUM_THREADS=1
sha256sum "$R/root-u08-actual-unscaled-pair-v2/ActualOldRetainedPairCenteredMass432.olean" "$R/b7-lane/objects/B7ActualOldOriginalAPMasslessContactZero432.olean" "$R/b7-lane/objects/B7ActualOldOrderedWordSourceBasis432.olean" > input-objects.sha256
sha256sum ActualOldRetainedPairMassOriginZero432.lean >> input-objects.sha256
timeout 600 "$R/toolchain/bin/lean" -j1 --trust=0 -o ActualOldRetainedPairMassOriginZero432.candidate.olean ActualOldRetainedPairMassOriginZero432.lean > ActualOldRetainedPairMassOriginZero432.log 2>&1
! grep -Ei 'error|sorryAx|declaration uses.*sorry|unsolved goals' ActualOldRetainedPairMassOriginZero432.log
mv ActualOldRetainedPairMassOriginZero432.candidate.olean ActualOldRetainedPairMassOriginZero432.olean
sha256sum ActualOldRetainedPairMassOriginZero432.{lean,log,olean}
