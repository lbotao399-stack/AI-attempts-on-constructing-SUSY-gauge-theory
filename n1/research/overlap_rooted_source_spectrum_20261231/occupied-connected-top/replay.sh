#!/bin/bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
# Lean resolves the first XuGap namespace; retain old checked oleans via
# symlinks only in this fresh overlay. Do not edit the original owner/cache.
for f in ../occupied-car/lib/XuGap/*.olean; do
  ln -sf "../../$f" donor/XuGap/"$(basename "$f")"
done
for f in donor/NativeIndexSlice.lean donor/XuGap/ActualNativeTorusWeight.lean   donor/XuGap/ActualU03NativeConnectedCoverCard948.lean donor/OriginalActualReadWindowPathCover948.lean   ActualFineRootSeparation.lean FineSeamCounterexample.lean ActualFineCoverCharge.lean ActualConnectedSpare.lean ActualConnectedNormalization.lean; do
  echo "REPLAY $f"
  if [[ "$f" = donor/* ]]; then R="$HERE/donor"; else R="$HERE"; fi
  "$HERE/lean-here.sh" -j1 --trust=0 -DwarningAsError=true -R "$R" -o "$HERE/${f%.lean}.olean" "$HERE/$f"
done
echo EXIT=0
