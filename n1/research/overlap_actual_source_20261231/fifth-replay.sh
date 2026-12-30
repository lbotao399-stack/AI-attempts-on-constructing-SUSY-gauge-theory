#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?owner project}" && pwd)
s16=$(cd "${2:?Step16 lib}" && pwd)
s18=$(cd "${3:?Step18 lib}" && pwd)
s17=$(cd "${4:?first Step17 lib}" && pwd)
sup=$(cd "${5:?supplement lib}" && pwd)
third=$(cd "${6:?third lib}" && pwd)
fourth=$(cd "${7:?fourth lib}" && pwd)
owner=$(cd "${8:?selected owner lib}" && pwd)
out=${9:-$(mktemp -d /tmp/step17-fifth.XXXXXX)}
mkdir -p "$out"/{src/Step17Fifth,lib/Step17Fifth,logs}
out=$(cd "$out" && pwd)
python3 -I -B - "$root" "$s16" "$s17" "$s18" "$sup" "$third" "$fourth" "$out/src/Step17Fifth" <<'PY'
from pathlib import Path
import sys
root,s16,s17,s18,sup,third,fourth,out=map(Path,sys.argv[1:])
order=[
('joint-uniform-control','TranslatedModes TranslatedJoint UniformLocalized'),
('corrected-uniform-control','BoxWords RankBounds LogBound MeanCorrection CorrectedLinearity LocalFromUniform ActualCorrectedHierarchy'),
('auxiliary-boundary','FineBoundaryTopology FineWilsonFactor FineHaarSplit FineReflection FineReflectionWeight ReflectedFineHaar FineCoarseCrossing MidpointColorBinding'),
('occupied-marked-bridge/donor','OriginalOffcapInheritedThreeListPair948 OriginalActualRectangularThreeListContraction948 OriginalActualThreeListArgumentMatrices948 OriginalActualWickOrderedRecords851 OriginalActualWickRecordCoverage851'),
('occupied-marked-bridge','ActualMarkedProducts ActualMarkedCorrelation ActualMarkedRawRoster')]
names={n for _,line in order for n in line.split()}
maps={n:'Step17Fifth.'+n for n in names}
for lib,ns in [(s16,'Step16Prep'),(s17,'Step17Packet'),(s18,'Step18Packet'),(sup,'Step17Supplement'),(third,'Step17Third'),(fourth,'Step17Fourth')]:
 for p in (lib/ns).glob('*.olean'):
  if p.stem.startswith('Audit') or p.stem=='Combined':continue
  if p.stem in maps:raise Exception(f'Collision {p.stem}')
  maps[p.stem]=ns+'.'+p.stem
def remap(src):
 lines=[]
 for l in src.splitlines(keepends=True):
  if l.startswith('import '):
   d=l.strip().split()[1]
   if d in maps:l=l.replace('import '+d,'import '+maps[d],1)
  lines.append(l)
 return ''.join(lines)
stack=[]
for folder,line in order:
 for n in line.split():
  p=root/folder/(n+'.lean');(out/(n+'.lean')).write_text(remap(p.read_text()));stack.append(n)
for folder,n in [('joint-uniform-control','AuditUniform'),('corrected-uniform-control','AuditCorrectedUniform')]:
 (out/(n+'.lean')).write_text(remap((root/folder/'Audit.lean').read_text()));stack.append(n)
(out/'Combined.lean').write_text(''.join('import Step17Fifth.'+n+'\n' for n in sorted(names)))
stack.append('Combined')
(out/'order.txt').write_text('\n'.join(stack)+'\n')
PY
cd "$project"
while IFS= read -r m; do
 echo "Replay $m"
 lake env bash -c 'export LEAN_PATH="$1/lib:$3:$4:$5:$6:$8:$7:$9:$LEAN_PATH"; lean --root="$1/src" --trust=0 -Dlinter.unusedSimpArgs=false -o "$1/lib/Step17Fifth/$2.olean" "$1/src/Step17Fifth/$2.lean"' _ "$out" "$m" "$s16" "$s18" "$s17" "$sup" "$third" "$fourth" "$owner" > "$out/logs/$m.log" 2>&1 || { cat "$out/logs/$m.log"; exit 1; }
done < "$out/src/Step17Fifth/order.txt"
python3 -I -B - "$out/logs" <<'PY'
from pathlib import Path
import re,sys
names=set()
for f in sorted(Path(sys.argv[1]).glob('*.log')):
 s=f.read_text();assert 'error:' not in s and 'sorryAx' not in s,f
 a=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s)
 for n,ax in a:assert set(x.strip() for x in ax.split(',')) <= {'propext','Classical.choice','Quot.sound'},(n,ax)
 free=re.findall(r"'([^']+)' does not depend on any axioms",s)
 names.update(n for n,_ in a);names.update(free);print(f.name,len(a)+len(free))
print(f'PASS: {len(names)} distinct fifth-lane declarations, standard axioms or axiom-free.')
PY
