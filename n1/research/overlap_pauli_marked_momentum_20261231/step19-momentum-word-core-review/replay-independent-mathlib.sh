#!/usr/bin/env bash
set -euo pipefail
V=$(cd "$(dirname "$0")" && pwd)
R=$(cd "$V/../.." && pwd)
D="$R/issue1655-review/step19-momentum-word-core"
SR="$R/issue1655-review/step19-spectral-flow-review"
P="$R/issue1655-review/step16-prep/owner/project"
M=$(realpath "$P/.lake/packages/mathlib")
export PATH="$R/lean-tools/lean-4.32.0-linux/bin:$PATH"
(cd "$D" && sha256sum -c SHA256SUMS)
test "$(git -C "$M" rev-parse HEAD)" = 81a5d257c8e410db227a6665ed08f64fea08e997
(cd "$M" && sha256sum -c "$D/MATHLIB_SHA256SUMS")
test "$(df -Pk "$P"|tail -1|awk '{print $4}')" -ge 900000
mkdir -p "$V/lib" "$V/replay-oleans"
python3 "$D/overlay.py" "$SR/lib" "$V/lib" "$D/deps.txt"
cd "$P"
while read -r m; do
 git -C "$M" show HEAD:"$m.lean" | cmp - "$M/$m.lean"
 free_kb=$(df -Pk .|tail -1|awk '{print $4}')
 test "$free_kb" -ge 900000 || { echo "Disk guard FAILED: $free_kb KiB"; exit 1; }
 echo "Disk free $free_kb KiB before $m"
 lake env bash -c 'export LEAN_PATH="$1/lib:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$2" -o "$1/lib/$3.olean" "$2/$3.lean"' _ "$V" "$M" "$m"
 echo "EXIT0: $m"
done < "$D/deps.txt"
