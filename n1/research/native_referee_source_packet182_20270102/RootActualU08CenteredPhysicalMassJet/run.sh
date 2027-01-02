#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$(cd .. && pwd)"
export LEAN_PATH="$R/b7-lane/objects:$R/mathlib/.lake/build/lib/lean"
for d in "$R"/mathlib/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
export LEAN_NUM_THREADS=1
sha256sum "$R/b7-lane/objects/ActualOldPhysicalRetainedMassInsertion432.olean" > input-objects.sha256
sha256sum "$R/b7-lane/objects/ActualOldRetainedIndexFourOrigin432.olean" >> input-objects.sha256
sha256sum ActualOldCenteredPhysicalRetainedMassJet432.lean >> input-objects.sha256
timeout 600 "$R/toolchain/bin/lean" -j1 --trust=0 -o ActualOldCenteredPhysicalRetainedMassJet432.candidate.olean ActualOldCenteredPhysicalRetainedMassJet432.lean > ActualOldCenteredPhysicalRetainedMassJet432.log 2>&1
! grep -Ei 'error|sorryAx|declaration uses.*sorry|unsolved goals' ActualOldCenteredPhysicalRetainedMassJet432.log
mv ActualOldCenteredPhysicalRetainedMassJet432.candidate.olean ActualOldCenteredPhysicalRetainedMassJet432.olean
sha256sum ActualOldCenteredPhysicalRetainedMassJet432.{lean,log,olean}
