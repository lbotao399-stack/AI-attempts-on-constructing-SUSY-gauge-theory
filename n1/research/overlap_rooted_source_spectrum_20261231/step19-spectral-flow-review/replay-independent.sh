#!/usr/bin/env bash
# Run from this review directory, against the exact locked source and prior independently compiled generator.
set -euo pipefail
V=$(cd "$(dirname "$0")" && pwd)
R=$(cd "$V/../.." && pwd)
D="$R/issue1655-review/step19-spectral-flow"
P="$R/issue1655-review/step16-prep/owner/project"
T="$R/issue1655-review/step18-prep"
G="$R/issue1655-review/step19-generator"
GV="$R/issue1655-review/step19-generator-review"
export PATH="$R/lean-tools/lean-4.32.0-linux/bin:$PATH"
(cd "$D" && sha256sum -c SHA256SUMS)
(cd "$G" && sha256sum -c SHA256SUMS)
cd "$P"
M=$(realpath .lake/packages/mathlib)
test "$(git -C "$M" rev-parse HEAD)" = 81a5d257c8e410db227a6665ed08f64fea08e997
(cd "$M" && sha256sum -c "$D/MATHLIB_SHA256SUMS")
# Rebuild in reviewer-only overlay; never output to authored directory.
mkdir -p "$V/lib" "$V/replay-oleans"
# Initial overlay generation only. If prior reviewer build exists, preserve
# its independent object dirs and rebuild exact leaves in place.
if [[ ! -d "$V/lib/Mathlib" ]]; then
  python3 "$D/overlay.py" "$GV/lib" "$V/lib" "$D/deps.txt"
fi
while read -r m; do
  git -C "$M" show HEAD:"$m.lean" | cmp - "$M/$m.lean"
  lake env bash -c 'export LEAN_PATH="$1/lib:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$2" -o "$1/lib/$3.olean" "$2/$3.lean"' _ "$V" "$M" "$m"
  echo "EXIT0: $m"
done < "$D/deps.txt"
for m in SpectralProfiles SpectralPower ActualResolvent; do
  lake env bash -c 'export LEAN_PATH="$1/lib:$1/replay-oleans:$2/replay-oleans:$3:$3/words:$3/hilbert:$3/semigroup:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$4" -o "$1/replay-oleans/$5.olean" "$4/$5.lean"' _ "$V" "$GV" "$T" "$D" "$m"
  echo "EXIT0: $m"
done
lake env bash -c 'export LEAN_PATH="$1/lib:$1/replay-oleans:$2/replay-oleans:$3:$3/words:$3/hilbert:$3/semigroup:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$4" "$4/Audit.lean"' _ "$V" "$GV" "$T" "$D" | tee "$V/axiom-replay.log"
python3 -I -B "$V/check_audit.py" "$D" "$V/axiom-replay.log"
python3 -I -B "$V/check_spectral_review.py"
