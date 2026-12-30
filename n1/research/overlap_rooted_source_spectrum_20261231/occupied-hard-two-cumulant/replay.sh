#!/bin/bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
for f in ActualHeldGaugeCumulant.lean ActualHeldFineStencil.lean; do
  echo "REPLAY $f"
  "$HERE/lean-here.sh" -j1 --trust=0 -DwarningAsError=true -R "$HERE" -o "$HERE/${f%.lean}.olean" "$HERE/$f"
done
echo 'EXIT=0'
