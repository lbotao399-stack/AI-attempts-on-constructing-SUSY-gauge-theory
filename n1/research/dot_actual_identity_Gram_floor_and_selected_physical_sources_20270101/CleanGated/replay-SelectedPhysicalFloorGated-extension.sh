#!/bin/bash
set -e
R=$(cd "$(dirname "$0")" && pwd); cd "$R"
D="$R/packet21-SelectedPhysicalFloorFromIdentityRows-clean"
# Wait only for original clean source root completion. 
while ! grep -q 'PASS exact clean original selected physical floor from identity rows' "$R/packet21-SelectedPhysicalFloorFromIdentityRows-clean.log"; do
 if grep -q 'Traceback' "$R/packet21-SelectedPhysicalFloorFromIdentityRows-clean.log"; then exit 1; fi
 sleep 5
done
export LEAN_PATH="$D:$R/mathlib/.lake/build/lib/lean:$(find "$R/mathlib/.lake/packages" -type d -path '*/.lake/build/lib/lean' | paste -sd: -)"
export PATH="$R/toolchain/bin:$PATH"
cd "$D"
for m in ActualOldNativeSelectedFloorWeakTolerances432 ActualOldNativeSelectedPhysicalFloorFromGatedIdentityRows432; do
 cp "$R/author-lane/$m.lean" "$m.lean"
 lean -j1 --trust=0 -o "$m.olean" "$m.lean" >"logs/$m.log" 2>&1
 if grep -qE 'sorryAx|error:' "logs/$m.log";then cat "logs/$m.log";exit 1;fi
 leanchecker -v "$m" >"logs/$m.kernel.log" 2>&1
 grep -q "replaying $m" "logs/$m.kernel.log"
 echo "PASS clean exact $m"
done
