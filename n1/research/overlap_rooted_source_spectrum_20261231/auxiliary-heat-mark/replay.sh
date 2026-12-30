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
R=$(mktemp -d /tmp/auxiliary-heat-mark-replay.XXXXXX)
trap 'rm -rf "$R"' EXIT
mods=(RootedMarkRows SlackPowerRows ActualFineMarkGeometry ActualFineMarkHRoot RootedProjectorDiff ActualAbsMark ActualHeatDuhamel ActualLinkMarkCost ActualSupportLocalTurn ActualProjectedHeatMark ActualFineGroupMarkReceiver)
for m in "${mods[@]}"; do cp "$D/$m.lean" "$R/"; done
cd "$P/step16-prep/owner/project"
export PATH="$W/lean-tools/lean-4.32.0-linux/bin:$PATH"
export LEAN_PATH="$R:$S/auxiliary-boundary:$S/auxiliary-local-heat:$S/auxiliary-heat-error:$S/auxiliary-midpoint:$S/occupied-car/lib:$S/occupied-native:$S/occupied-orientation:$S/occupied-reference/lib:$S/occupied-reference:$S/occupied-bilinear/lib:$S/occupied-bilinear:$S/bilinear:$("$D/cached-lean-path.sh" "$P")"
lean --version
for m in "${mods[@]}"; do
  guard
  echo "=== $m ==="
  lean -R "$R" --trust=0 -DwarningAsError=true -j1 -o "$R/$m.olean" "$R/$m.lean" | tee "$R/$m.audit"
done
python - "$R" <<'PY'
import pathlib,sys
names=set()
for path in pathlib.Path(sys.argv[1]).glob('*.audit'):
    for line in path.read_text().splitlines():
        if 'depends on axioms: [' in line:
            axes=line.split('[',1)[1].strip(']').split(', ')
            assert set(axes)<={'propext','Classical.choice','Quot.sound',''},line
            names.add(line.split("'")[1])
        elif 'does not depend on any axioms' in line: names.add(line.split("'")[1])
        else: raise SystemExit('unexpected Lean diagnostic: '+line)
assert names
print(len(names),'distinct standard-only/axiom-free audits.')
PY
cd "$D"
python -I -B check_mark.py
echo '11 modules, exact diagnostics: EXIT0'
