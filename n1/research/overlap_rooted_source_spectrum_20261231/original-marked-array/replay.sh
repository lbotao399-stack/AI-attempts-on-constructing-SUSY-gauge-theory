#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../../.." && pwd)
T="$ROOT/issue1655-review/step17-source-prep"; P="$ROOT/issue1655-review/step16-prep/owner/project"
export PATH="$ROOT/lean-tools/lean-4.32.0-linux/bin:$PATH"
(cd "$T/occupied-marked-bridge" && sha256sum -c SOURCE_SHA256SUMS && sha256sum -c REPLAY_SHA256SUMS && sha256sum -c DEPENDENCY_LOCKS.txt)
for m in LiteralRecordBudget RectangularRecordBudget; do
  "$D/compile.sh" "$m" > "$D/$m.log" 2>&1 || { cat "$D/$m.log"; exit 1; }
  echo "EXIT0: $m"
done
cd "$P"
lake env bash -c 'export LEAN_PATH="$1:$2/occupied-marked-bridge/donor:$2/occupied-car/lib:$2/occupied-native:$2/occupied-orientation:$2/occupied-reference/lib:$2/occupied-reference:$2/occupied-marked-bridge/lib:$2/occupied-bilinear/lib:$2/occupied-bilinear:$2/bilinear:$2/occupied-integrated:$2/occupied-marked-bridge:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true "$1/Audit.lean"' _ "$D" "$T" > "$D/axioms.log" 2>&1
python3 -I -B - "$D/axioms.log" "$D/Audit.lean" <<'PY'
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text();a=Path(sys.argv[2]).read_text()
reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s)
free=re.findall(r"'([^']+)' does not depend on any axioms",s)
expected=set(re.findall(r'^#print axioms (\S+)',a,re.M))
assert {n for n,_ in reports}|set(free)==expected
for name,axiom in reports:
    assert set(x.strip() for x in axiom.split(',')) <= {'propext','Classical.choice','Quot.sound'}, (name,axiom)
assert 'sorryAx' not in s and 'error:' not in s
print('PASS:',len(reports),'standard-axiom reports +',len(free),'axiom-free =',len(expected),'new declarations')
PY
python3 -I -B "$D/check_records.py"
