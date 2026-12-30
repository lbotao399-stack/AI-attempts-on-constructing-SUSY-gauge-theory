#!/bin/bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
./prepare-mathlib.sh
for m in ActualRelativeCells ActualRelativeCellSteps ActualRelativeInternalBound ActualRelativeCrossingBound ActualRelativeReplica ActualRelativeSupportedIntegral ActualPrincipalSU2Log ActualRelativeLogHaar; do
  echo "REPLAY $m.lean"
  ./lean-here.sh -j1 --trust=0 -DwarningAsError=true -R "$HERE" -o "$HERE/$m.olean" "$HERE/$m.lean"
done
echo 'REPLAY AuditRelativeChart.lean'
./lean-here.sh -j1 --trust=0 -DwarningAsError=true -R "$HERE" "$HERE/AuditRelativeChart.lean"
echo EXIT=0
