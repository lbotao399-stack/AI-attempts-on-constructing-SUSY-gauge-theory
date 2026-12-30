#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?owner project}" && pwd)
s16=$(cd "${2:?Step16 lib}" && pwd)
s18=$(cd "${3:?Step18 lib}" && pwd)
s17=$(cd "${4:?first Step17 lib}" && pwd)
owner=$(cd "${5:?selected owner lib}" && pwd)
out=${6:-$(mktemp -d /tmp/step17-supplement.XXXXXX)}
mkdir -p "$out"/{src/Step17Supplement,lib/Step17Supplement,logs}
out=$(cd "$out" && pwd)
python3 -I -B - "$root" "$s17" "$s18" "$out/src/Step17Supplement" <<'PY'
from pathlib import Path
import sys
root,s17,s18,out=map(Path,sys.argv[1:])
order={
'no-wrap':'SampleGeometry IntegerMeshCovariance NearestMeshBinding',
'actual-exponent':'GradedConvolution ActualExponent ExponentIdentities FiniteCoefficientLimits PhysicalExponentReceiver PhysicalScalarLawsLimit',
'translation-average':'ResidueAverage CoefficientTransport ProductAverage',
'actual-log':'NilpotentLog ConnectedLogIdentities CompactCoefficientLimits ActualConnectedAverage CellAveragingLimit ConnectedSourceLimits GridQuadrature CanonicalConnectedLimit',
'occupied-bilinear':'BilinearBirthReading OwnerExactPair OwnerStep11Binding OwnerAudit'
}
names={n for line in order.values() for n in line.split()}
old17={p.stem for p in (s17/'Step17Packet').glob('*.olean')}
old18={p.stem for p in (s18/'Step18Packet').glob('*.olean')}
def remap(src):
 lines=[]
 for l in src.splitlines(keepends=True):
  if l.startswith('import '):
   d=l.strip().split()[1]
   if d in names:l=l.replace('import ','import Step17Supplement.',1)
   elif d in old17:l=l.replace('import ','import Step17Packet.',1)
   elif d in old18:l=l.replace('import ','import Step18Packet.',1)
  lines.append(l)
 return ''.join(lines)
for folder,line in order.items():
 for n in line.split(): (out/(n+'.lean')).write_text(remap((root/folder/(n+'.lean')).read_text()))
for folder,n in [('no-wrap','AuditNoWrap'),('translation-average','AuditAverage')]:
 (out/(n+'.lean')).write_text(remap((root/folder/'Audit.lean').read_text()))
(out/'Combined.lean').write_text(''.join('import Step17Supplement.'+n+'\n' for n in names if n!='OwnerAudit')+'\n#check Step17Prep.Log.connectedProductPSD\n')
(out/'order.txt').write_text('\n'.join(n for line in order.values() for n in line.split())+'\nAuditNoWrap\nAuditAverage\nCombined\n')
PY
cd "$project"
while IFS= read -r m; do
 echo "Replay $m"
 lake env bash -c 'export LEAN_PATH="$1/lib:$3:$4:$5:$6:$LEAN_PATH"; lean --root="$1/src" -o "$1/lib/Step17Supplement/$2.olean" "$1/src/Step17Supplement/$2.lean"' _ "$out" "$m" "$s16" "$s18" "$s17" "$owner" > "$out/logs/$m.log" 2>&1 || { cat "$out/logs/$m.log"; exit 1; }
done < "$out/src/Step17Supplement/order.txt"
python3 -I -B - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
names=set()
for f in sorted(Path(sys.argv[1]).glob('*.log')):
 s=f.read_text()
 assert 'error:' not in s and 'sorryAx' not in s, f
 a=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s)
 for n,ax in a:assert set(x.strip() for x in ax.split(',')) <= {'propext','Classical.choice','Quot.sound'},(n,ax)
 free=re.findall(r"'([^']+)' does not depend on any axioms",s)
 names.update(n for n,_ in a);names.update(free)
 print(f.name,len(a)+len(free))
print(f'PASS: {len(names)} distinct supplement declarations, standard axioms or axiom-free.')
PY
