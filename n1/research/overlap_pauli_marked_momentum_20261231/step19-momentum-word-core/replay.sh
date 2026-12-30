#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../.." && pwd)
P="$ROOT/issue1655-review/step16-prep/owner/project"; G="$ROOT/issue1655-review/step19-generator"; T="$ROOT/issue1655-review/step18-prep"; R="$ROOT/issue1655-review/step19-spectral-flow"; U="$ROOT/issue1655-review/step19-real-time"; D19="$ROOT/issue1655-review/step19-real-time-generator"; S19="$ROOT/issue1655-review/step19-spacetime"; H19="$ROOT/issue1655-review/step19-heat-word-core"
export PATH="$ROOT/lean-tools/lean-4.32.0-linux/bin:$PATH"
for p in "$H19" "$S19" "$D19" "$U" "$R" "$G"; do (cd "$p" && sha256sum -c SHA256SUMS); done
cd "$P"; M=$(realpath .lake/packages/mathlib)
[[ $(git -C "$M" rev-parse HEAD) == 81a5d257c8e410db227a6665ed08f64fea08e997 ]]
(cd "$M" && sha256sum -c "$D/MATHLIB_SHA256SUMS")
while read -r m; do test -f "$D/lib/$m.olean"; done < "$D/deps.txt"
for m in SchwartzDirectionalShift HalfProfilePlant CompactWordMomentum CompactMixedMomentum JointWordLeibniz; do
  bash "$D/compile.sh" "$m" > "$D/$m.log" 2>&1 || { cat "$D/$m.log"; exit 1; }
  echo "EXIT0: $m"
done
lake env bash -c 'export LEAN_PATH="$1/lib:$7:$8:$4/lib:$1:$2:$2/words:$2/hilbert:$2/semigroup:$3:$4:$5:$6:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true "$1/Audit.lean"' _ "$D" "$T" "$G" "$R" "$U" "$D19" "$S19" "$H19" > "$D/axioms.log" 2>&1
python3 -I -B - "$D/axioms.log" "$D/Audit.lean" <<'PY'
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text(); a=Path(sys.argv[2]).read_text()
reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s)
free=re.findall(r"'([^']+)' does not depend on any axioms",s)
expected=set(re.findall(r'^#print axioms (\S+)',a,re.M))
assert {n for n,_ in reports}|set(free)==expected
for name,axiom in reports:
    assert set(x.strip() for x in axiom.split(',')) <= {'propext','Classical.choice','Quot.sound'}, (name,axiom)
assert 'sorryAx' not in s and 'error:' not in s
print('PASS:',len(reports),'standard-axiom reports +',len(free),'axiom-free =',len(expected),'new declarations')
PY
python3 -I -B "$D/check_shift.py"
