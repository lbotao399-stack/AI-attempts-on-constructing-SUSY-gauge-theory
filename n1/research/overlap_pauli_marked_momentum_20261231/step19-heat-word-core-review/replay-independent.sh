#!/usr/bin/env bash
set -euo pipefail
V=$(cd "$(dirname "$0")" && pwd)
R=$(cd "$V/../.." && pwd)
D="$R/issue1655-review/step19-heat-word-core"
HR="$R/issue1655-review/step19-real-time-review"
SR="$R/issue1655-review/step19-spectral-flow-review"
GR="$R/issue1655-review/step19-generator-review"
P="$R/issue1655-review/step16-prep/owner/project"
T="$R/issue1655-review/step18-prep"
export PATH="$R/lean-tools/lean-4.32.0-linux/bin:$PATH"
(cd "$D" && sha256sum -c SHA256SUMS)
for f in step19-generator step19-spectral-flow step19-real-time; do
 (cd "$R/issue1655-review/$f" && sha256sum -c "$R/issue1655-review/$f-review/reviewed-source-sha256.txt")
done
mkdir -p "$V/replay-oleans"
cd "$P"
for m in HeatGraphProfiles EnergyGraphPowers CompactHeatWords CompactPlantDensity CompactGraphCore; do
 free_kb=$(df -Pk . | tail -1 | awk '{print $4}')
 test "$free_kb" -ge 900000 || { echo "Disk guard FAILED: $free_kb KiB"; exit 1; }
 echo "Disk free $free_kb KiB before $m"
 lake env bash -c 'export LEAN_PATH="$3/lib:$1/replay-oleans:$2/replay-oleans:$3/replay-oleans:$4/replay-oleans:$5:$5/words:$5/hilbert:$5/semigroup:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$6" -o "$1/replay-oleans/$7.olean" "$6/$7.lean"' _ "$V" "$HR" "$SR" "$GR" "$T" "$D" "$m"
 echo "EXIT0: $m"
done
lake env bash -c 'export LEAN_PATH="$3/lib:$1/replay-oleans:$2/replay-oleans:$3/replay-oleans:$4/replay-oleans:$5:$5/words:$5/hilbert:$5/semigroup:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$6" "$6/Audit.lean"' _ "$V" "$HR" "$SR" "$GR" "$T" "$D" > "$V/axiom-replay.log"
python3 -I -B "$V/check_audit.py" "$D" "$V/axiom-replay.log"
(cd "$D" && sha256sum -c SHA256SUMS)
python3 -I -B "$V/check_heat_core_review.py"
