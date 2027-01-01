#!/usr/bin/env bash
set -euo pipefail
V=$(cd "$(dirname "$0")" && pwd)
R=$(cd "$V/../.." && pwd)
D="$R/issue1655-review/step19-spacetime"
TR="$R/issue1655-review/step19-real-time-generator-review"
HR="$R/issue1655-review/step19-real-time-review"
SR="$R/issue1655-review/step19-spectral-flow-review"
GR="$R/issue1655-review/step19-generator-review"
P="$R/issue1655-review/step16-prep/owner/project"
T="$R/issue1655-review/step18-prep"
export PATH="$R/lean-tools/lean-4.32.0-linux/bin:$PATH"
(cd "$D" && sha256sum -c SHA256SUMS)
for f in step19-generator step19-spectral-flow step19-real-time step19-real-time-generator; do
 (cd "$R/issue1655-review/$f" && sha256sum -c "$R/issue1655-review/$f-review/reviewed-source-sha256.txt")
done
mkdir -p "$V/replay-oleans"
cd "$P"
for m in SpacetimeTranslation DirectionAverage DirectionalMomentum CommonMomentumDomain DirectionLinearity; do
lake env bash -c 'export LEAN_PATH="$4/lib:$1/replay-oleans:$2/replay-oleans:$3/replay-oleans:$4/replay-oleans:$5/replay-oleans:$6:$6/words:$6/hilbert:$6/semigroup:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$7" -o "$1/replay-oleans/$8.olean" "$7/$8.lean"' _ "$V" "$TR" "$HR" "$SR" "$GR" "$T" "$D" "$m"
echo "EXIT0: $m"
done
lake env bash -c 'export LEAN_PATH="$4/lib:$1/replay-oleans:$2/replay-oleans:$3/replay-oleans:$4/replay-oleans:$5/replay-oleans:$6:$6/words:$6/hilbert:$6/semigroup:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$7" "$7/Audit.lean"' _ "$V" "$TR" "$HR" "$SR" "$GR" "$T" "$D" > "$V/axiom-replay.log"
lake env bash -c 'export LEAN_PATH="$4/lib:$1/replay-oleans:$2/replay-oleans:$3/replay-oleans:$4/replay-oleans:$5/replay-oleans:$6:$6/words:$6/hilbert:$6/semigroup:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$1" "$1/AuditExtra.lean"' _ "$V" "$TR" "$HR" "$SR" "$GR" "$T" > "$V/axiom-extra.log"
python3 -I -B "$V/check_audit.py" "$D" "$V/axiom-replay.log" "$V/axiom-extra.log"
(cd "$D" && sha256sum -c SHA256SUMS)
python3 -I -B "$V/check_momentum_review.py"
