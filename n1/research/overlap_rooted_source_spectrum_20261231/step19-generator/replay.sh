#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../.." && pwd)
T="$ROOT/issue1655-review/step18-prep"; P="$ROOT/issue1655-review/step16-prep/owner/project"
export PATH="$ROOT/lean-tools/lean-4.32.0-linux/bin:$PATH"
(cd "$T/packet" && sha256sum -c SHA256SUMS)
(cd "$ROOT" && sha256sum -c "$T/semigroup/SHA256SUMS")
(cd "$T/hilbert" && sha256sum -c source-sha256.txt)
cmp "$T/PhysicalCompactReconstruction.lean" "$T/packet/PhysicalCompactReconstruction.lean"
cmp "$T/semigroup/CanonicalOSFlow.lean" "$T/packet/semigroup/CanonicalOSFlow.lean"
cmp "$T/semigroup/CanonicalSourceFlow.lean" "$T/packet/semigroup/CanonicalSourceFlow.lean"
"$D/compile-mathlib.sh" > "$D/mathlib-build.log" 2>&1 || { cat "$D/mathlib-build.log"; exit 1; }
cat "$D/mathlib-build.log"
for m in FlowAverage FlowDerivative SelfAdjointGenerator GeneratorDomain PhysicalGenerator; do
  "$D/compile.sh" "$m" > "$D/$m.log" 2>&1 || { cat "$D/$m.log"; exit 1; }
  echo "EXIT0: $m"
done
cd "$P"
lake env bash -c 'export LEAN_PATH="$1/lib:$1:$2:$2/words:$2/hilbert:$2/semigroup:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true "$1/Audit.lean"' _ "$D" "$T" > "$D/axioms.log" 2>&1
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
python3 -I -B "$D/check_generator.py"
