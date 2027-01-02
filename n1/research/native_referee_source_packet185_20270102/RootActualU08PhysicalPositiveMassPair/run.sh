#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$(cd .. && pwd)"
export LEAN_PATH="$R/b7-lane/objects:$R/mathlib/.lake/build/lib/lean"
for d in "$R"/mathlib/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
export LEAN_NUM_THREADS=1
sha256sum "$R/b7-lane/objects/ActualOldRetainedPairedEnergy432.olean" > input-objects.sha256
sha256sum "$R/b7-lane/objects/ActualOldRetainedPairCenteredMass432.olean" >> input-objects.sha256
sha256sum "$R/b7-lane/objects/ActualOldAbstractPartner432.olean" >> input-objects.sha256
sha256sum ActualOldRetainedPositiveMassPair432.lean >> input-objects.sha256
timeout 600 "$R/toolchain/bin/lean" -j1 --trust=0 -o ActualOldRetainedPositiveMassPair432.candidate.olean ActualOldRetainedPositiveMassPair432.lean > ActualOldRetainedPositiveMassPair432.log 2>&1
! grep -Ei 'error|sorryAx|declaration uses.*sorry|unsolved goals' ActualOldRetainedPositiveMassPair432.log
mv ActualOldRetainedPositiveMassPair432.candidate.olean ActualOldRetainedPositiveMassPair432.olean
sha256sum ActualOldRetainedPositiveMassPair432.{lean,log,olean}
