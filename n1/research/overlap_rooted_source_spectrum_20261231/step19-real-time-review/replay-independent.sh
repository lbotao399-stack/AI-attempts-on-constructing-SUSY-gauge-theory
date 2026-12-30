#!/usr/bin/env bash
# Requires exact source and preceding independent generator/spectral review outputs.
set -euo pipefail
V=$(cd "$(dirname "$0")" && pwd)
R=$(cd "$V/../.." && pwd)
D="$R/issue1655-review/step19-real-time"
SR="$R/issue1655-review/step19-spectral-flow-review"
GR="$R/issue1655-review/step19-generator-review"
P="$R/issue1655-review/step16-prep/owner/project"
T="$R/issue1655-review/step18-prep"
export PATH="$R/lean-tools/lean-4.32.0-linux/bin:$PATH"
(cd "$D" && sha256sum -c SHA256SUMS)
(cd "$R/issue1655-review/step19-generator" && sha256sum -c "$GR/reviewed-source-sha256.txt")
(cd "$R/issue1655-review/step19-spectral-flow" && sha256sum -c "$SR/reviewed-source-sha256.txt")
mkdir -p "$V/replay-oleans"
cd "$P"
for m in WeightedPhase RealTimeGroup; do
lake env bash -c 'export LEAN_PATH="$2/lib:$1/replay-oleans:$2/replay-oleans:$3/replay-oleans:$4:$4/words:$4/hilbert:$4/semigroup:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$5" -o "$1/replay-oleans/$6.olean" "$5/$6.lean"' _ "$V" "$SR" "$GR" "$T" "$D" "$m"
echo "EXIT0: $m"
done
lake env bash -c 'export LEAN_PATH="$2/lib:$1/replay-oleans:$2/replay-oleans:$3/replay-oleans:$4:$4/words:$4/hilbert:$4/semigroup:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$5" "$5/Audit.lean"' _ "$V" "$SR" "$GR" "$T" "$D" > "$V/axiom-replay.log"
python3 -I -B "$V/check_audit.py" "$D" "$V/axiom-replay.log"
(cd "$D" && sha256sum -c SHA256SUMS)
python3 -I -B "$V/check_phase_review.py"
