#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$(cd .. && pwd)"
export LEAN_PATH="$R/b7-lane/objects:$R/mathlib/.lake/build/lib/lean"
for d in "$R"/mathlib/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
export LEAN_NUM_THREADS=1
sha256sum "$R/b7-lane/objects/ActualOldRetainedMassInsertionSum432.olean" > input-objects.sha256
sha256sum "$R/b7-lane/objects/ActualOldRetainedPairMassJet432.olean" >> input-objects.sha256
sha256sum ActualOldPhysicalRetainedMassInsertion432.lean >> input-objects.sha256
timeout 600 "$R/toolchain/bin/lean" -j1 --trust=0 -o ActualOldPhysicalRetainedMassInsertion432.candidate.olean ActualOldPhysicalRetainedMassInsertion432.lean > ActualOldPhysicalRetainedMassInsertion432.log 2>&1
! grep -Ei 'error|sorryAx|declaration uses.*sorry|unsolved goals' ActualOldPhysicalRetainedMassInsertion432.log
mv ActualOldPhysicalRetainedMassInsertion432.candidate.olean ActualOldPhysicalRetainedMassInsertion432.olean
sha256sum ActualOldPhysicalRetainedMassInsertion432.{lean,log,olean}
