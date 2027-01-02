#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$(cd .. && pwd)"
export LEAN_PATH="$R/mathlib/.lake/build/lib/lean"
for d in "$R"/mathlib/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
export LEAN_NUM_THREADS=1
sha256sum ActualOldRetainedRunningScalar432.lean > input-objects.sha256
timeout 180 "$R/toolchain/bin/lean" -j1 --trust=0 -o ActualOldRetainedRunningScalar432.candidate.olean ActualOldRetainedRunningScalar432.lean > ActualOldRetainedRunningScalar432.log 2>&1
! grep -Ei 'error|sorryAx|declaration uses.*sorry|unsolved goals' ActualOldRetainedRunningScalar432.log
mv ActualOldRetainedRunningScalar432.candidate.olean ActualOldRetainedRunningScalar432.olean
sha256sum ActualOldRetainedRunningScalar432.{lean,log,olean}
