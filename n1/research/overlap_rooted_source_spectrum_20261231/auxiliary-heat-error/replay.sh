#!/usr/bin/env bash
set -euo pipefail
D=$(cd -- "$(dirname -- "$0")" && pwd)
P=$(cd "$D/../.." && pwd)
W=$(dirname "$P"); S="$P/step17-source-prep"
guard(){ test "$(df -Pk "$D" | tail -1 | awk '{print $4}')" -gt 850000; }
guard
cd "$D"
sha256sum -c SOURCE_SHA256SUMS
python -I -B provenance.py
R=$(mktemp -d /tmp/auxiliary-heat-error-replay.XXXXXX)
trap 'rm -rf "$R"' EXIT
mods=(ActualHeatPairCoefficient432 ActualLinkedHeatSpectrum ActualCompletePairFrame ActualPairCeiling PairedHeatKetError PairProductError ActualPairedKetError PairNormObstruction NativePairDiagonalHeat ActualHeatScheduleObstruction NativePairIsometry ActualPairScalar ActualPairForm GuardedNativeRead NativeHeatTrajectory)
for m in "${mods[@]}"; do cp "$D/$m.lean" "$R/"; done
cd "$P/step16-prep/owner/project"
export PATH="$W/lean-tools/lean-4.32.0-linux/bin:$PATH"
export LEAN_PATH="$R:$S/auxiliary-midpoint:$S/occupied-car/lib:$S/occupied-native:$S/occupied-orientation:$S/occupied-reference/lib:$S/occupied-reference:$S/occupied-bilinear/lib:$S/occupied-bilinear:$S/bilinear:$(lake env printenv LEAN_PATH)"
lean --version
for m in "${mods[@]}"; do
  guard
  echo "=== $m ==="
  lean -R "$R" --trust=0 -DwarningAsError=true -j1 -o "$R/$m.olean" "$R/$m.lean" | tee "$R/$m.audit"
done
python - "$R" <<'PY'
import pathlib,sys,collections
names=collections.Counter()
for path in pathlib.Path(sys.argv[1]).glob('*.audit'):
    for line in path.read_text().splitlines():
        if 'depends on axioms: [' in line:
            axioms=line.split('[',1)[1].strip(']').split(', ')
            assert set(axioms)<={'propext','Classical.choice','Quot.sound'},line
        elif 'does not depend on any axioms' not in line: raise AssertionError(line)
        names[line.split("'")[1]]+=1
assert names.total()==73 and len(names)==72,names
assert names['Step18Aux.Heat.actual_eigenpair_basis']==2
print('73 standard-only audit occurrences, 72 unique declarations.')
PY
python -I -B "$D/check_heat.py"
echo "15 modules, 73 audits, exact tests: EXIT0"
