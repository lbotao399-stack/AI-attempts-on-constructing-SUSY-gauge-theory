#!/bin/bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
for m in TreeCellsPort ActualRootTree ActualRootTreeHaar ActualRootTreeRead ActualRootTreeIntegral ActualRootTreeCorrelation; do
 echo "REPLAY $m.lean"
 ./lean-here.sh -j1 --trust=0 -DwarningAsError=true -R "$HERE" -o "$HERE/$m.olean" "$HERE/$m.lean"
done
echo "REPLAY AuditPhysicalTree.lean"
./lean-here.sh -j1 --trust=0 -DwarningAsError=true -R "$HERE" "$HERE/AuditPhysicalTree.lean"
echo "EXIT=0"
