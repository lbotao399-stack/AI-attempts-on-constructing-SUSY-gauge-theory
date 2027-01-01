#!/bin/bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$D/../.." && pwd)
W=$(dirname "$P")
S="$P/step17-source-prep"
test "$(df -Pk "$D" | tail -1 | awk '{print $4}')" -gt 850000
cd "$P/step16-prep/owner/project"
export PATH="$W/lean-tools/lean-4.32.0-linux/bin:$PATH"
export LEAN_PATH="$D:$S/auxiliary-heat-radial:$S/auxiliary-heat-arc:$S/auxiliary-heat-mark:$S/auxiliary-boundary:$S/auxiliary-local-heat:$S/auxiliary-heat-error:$S/auxiliary-midpoint:$S/occupied-car/lib:$S/occupied-native:$S/occupied-orientation:$S/occupied-reference/lib:$S/occupied-reference:$S/occupied-bilinear/lib:$S/occupied-bilinear:$S/bilinear:$("$D/cached-lean-path.sh" "$P")"
lean -R "$D" "$@"
