#!/usr/bin/env bash
set -euo pipefail
V=$(cd "$(dirname "$0")" && pwd)
R=$(cd "$V/../.." && pwd)
D="$R/issue1655-review/step19-momentum-word-core"
H="$R/issue1655-review/step19-heat-word-core-review"
S="$R/issue1655-review/step19-spacetime-review"
TR="$R/issue1655-review/step19-real-time-generator-review"
HR="$R/issue1655-review/step19-real-time-review"
SR="$R/issue1655-review/step19-spectral-flow-review"
GR="$R/issue1655-review/step19-generator-review"
P="$R/issue1655-review/step16-prep/owner/project"
T="$R/issue1655-review/step18-prep"
export PATH="$R/lean-tools/lean-4.32.0-linux/bin:$PATH"
(cd "$D" && sha256sum -c SHA256SUMS)
for f in step19-generator step19-spectral-flow step19-real-time step19-real-time-generator step19-spacetime step19-heat-word-core; do
 (cd "$R/issue1655-review/$f" && sha256sum -c "$R/issue1655-review/$f-review/reviewed-source-sha256.txt")
done
mkdir -p "$V/replay-oleans"
cd "$P"
# Reviewer-only overlay must already exist from narrow exact-leaf replay.
while read -r m; do test -f "$V/lib/$m.olean"; done < "$D/deps.txt"
PRE="$V/lib:$V/replay-oleans:$H/replay-oleans:$S/replay-oleans:$TR/replay-oleans:$HR/replay-oleans:$SR/replay-oleans:$GR/replay-oleans:$T:$T/words:$T/hilbert:$T/semigroup"
for m in SchwartzDirectionalShift HalfProfilePlant CompactWordMomentum CompactMixedMomentum JointWordLeibniz; do
 free_kb=$(df -Pk . | tail -1 | awk '{print $4}')
 test "$free_kb" -ge 900000 || { echo "Disk guard FAILED: $free_kb KiB"; exit 1; }
 echo "Disk free $free_kb KiB before $m"
 lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$2" -o "$3/replay-oleans/$4.olean" "$2/$4.lean"' _ "$PRE" "$D" "$V" "$m"
 echo "EXIT0: $m"
done
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$2" "$2/Audit.lean"' _ "$PRE" "$D" > "$V/axiom-replay.log"
python3 -I -B "$V/check_audit.py" "$D" "$V/axiom-replay.log"
(cd "$D" && sha256sum -c SHA256SUMS)
