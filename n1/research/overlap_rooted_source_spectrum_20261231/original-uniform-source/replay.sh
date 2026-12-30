#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../../.." && pwd)
P="$ROOT/issue1655-review/step16-prep/owner/project"; T="$ROOT/issue1655-review/step17-source-prep"; S="$ROOT/issue1655-review/step18-prep"
export PATH="$ROOT/lean-tools/lean-4.32.0-linux/bin:$PATH"
(cd "$T/corrected-uniform-control" && sha256sum -c SHA256SUMS)
(cd "$T/joint-uniform-control" && sha256sum -c SHA256SUMS)
(cd "$T/joint-source-realization" && sha256sum -c SHA256SUMS)
(cd "$T/joint-density" && sha256sum -c SHA256SUMS)
(cd "$T/joint-density-port" && sha256sum -c SHA256SUMS)
(cd "$T/source-jet-modulus" && sha256sum -c SOURCE_SHA256SUMS)
(cd "$ROOT/issue1655-review" && sha256sum -c "$T/source-jet-modulus/DEPENDENCY_SHA256SUMS")
(cd "$T/joint-density-port/rebound" && sha256sum -c <<'SUM'
a35c52dc9acef3c1b7dec7341272818bc40d3711717e5cc15fd96f0dc09678cd  FourierCoefficients.lean
16be215c08e87401427dd57634ba7ffc6faca78b951efdf6dd33a5006df201c6  TorusReconstruction.lean
SUM
)
for m in LinkPlaneBoxes; do
  "$D/compile.sh" "$m" > "$D/$m.log" 2>&1 || { cat "$D/$m.log"; exit 1; }
  echo "EXIT0: $m"
done
cd "$P"
lake env bash -c 'export LEAN_PATH="$1:$2/corrected-uniform-control:$2/joint-uniform-control:$2/joint-source-realization:$2/joint-density-port:$2/joint-density-port/rebound:$2/source-jet-modulus:$2/joint-density:$2/translation-average:$2/no-wrap:$2/actual-exponent:$2/actual-log:$2/subset:$2/translation:$3:$3/words:$3/hilbert:$3/semigroup:$LEAN_PATH"; lean "$1/Audit.lean"' _ "$D" "$T" "$S" > "$D/axioms.log" 2>&1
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
python3 -I -B "$D/check_geometry.py"
