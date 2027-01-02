#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$(cd .. && pwd)"
export LEAN_PATH="$R/b7-lane/objects:$R/mathlib/.lake/build/lib/lean"
for d in "$R"/mathlib/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
export LEAN_NUM_THREADS=1
sha256sum "$R/b7-lane/objects/ActualOldRetainedPairCenteredMass432.olean" > input-objects.sha256
sha256sum "$R/b7-lane/objects/B7ActualOldOriginalAPPlusContact432.olean" >> input-objects.sha256
sha256sum ActualOldRetainedCenteredEnergy432.lean >> input-objects.sha256
timeout 600 "$R/toolchain/bin/lean" -j1 --trust=0 -o ActualOldRetainedCenteredEnergy432.candidate.olean ActualOldRetainedCenteredEnergy432.lean > ActualOldRetainedCenteredEnergy432.log 2>&1
! grep -Ei 'error|sorryAx|declaration uses.*sorry|unsolved goals' ActualOldRetainedCenteredEnergy432.log
mv ActualOldRetainedCenteredEnergy432.candidate.olean ActualOldRetainedCenteredEnergy432.olean
sha256sum ActualOldRetainedCenteredEnergy432.{lean,log,olean}
