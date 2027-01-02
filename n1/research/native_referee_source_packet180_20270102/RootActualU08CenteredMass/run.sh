#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$(cd .. && pwd)"
export LEAN_PATH="$R/root-u08-actual-retained-mass-jet-v2:$R/b7-lane/objects:$R/mathlib/.lake/build/lib/lean"
for d in "$R"/mathlib/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
export LEAN_NUM_THREADS=1
sha256sum "$R/root-u08-actual-retained-mass-jet-v2/ActualOldRetainedPairMassJet432.olean" "$R/b7-lane/objects/B7ActualOldOriginalAPTwoWordWick432.olean" "$R/b7-lane/objects/B7ActualOldOriginalAPLocalWick432.olean" > input-objects.sha256
sha256sum ActualOldRetainedPairCenteredMass432.lean >> input-objects.sha256
timeout 600 "$R/toolchain/bin/lean" -j1 --trust=0 -o ActualOldRetainedPairCenteredMass432.candidate.olean ActualOldRetainedPairCenteredMass432.lean > ActualOldRetainedPairCenteredMass432.log 2>&1
! grep -Ei 'error|sorryAx|declaration uses.*sorry|unsolved goals' ActualOldRetainedPairCenteredMass432.log
mv ActualOldRetainedPairCenteredMass432.candidate.olean ActualOldRetainedPairCenteredMass432.olean
sha256sum ActualOldRetainedPairCenteredMass432.{lean,log,olean}
