#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?owner project}" && pwd)
s16=$(cd "${2:?Step16 lib}" && pwd)
s18=$(cd "${3:?Step18 lib}" && pwd)
s17=$(cd "${4:?first Step17 lib}" && pwd)
sup=$(cd "${5:?supplement lib}" && pwd)
third=$(cd "${6:?third lib}" && pwd)
owner=$(cd "${7:?selected owner lib}" && pwd)
out=${8:-$(mktemp -d /tmp/step17-fourth.XXXXXX)}
mkdir -p "$out"/src/{Step17Fourth,XuGap} "$out"/lib/{Step17Fourth,XuGap} "$out"/logs
out=$(cd "$out" && pwd)
# Reuse the exact three XuGap objects from the third replay; the additional
# historical XuGap modules share this module directory.
for f in "$third"/XuGap/*.olean; do ln -sfn "$f" "$out/lib/XuGap/$(basename "$f")"; done
python3 -I -B - "$root" "$s16" "$s17" "$s18" "$sup" "$third" "$out/src" <<'PY'
from pathlib import Path
import sys,json
root,s16,s17,s18,sup,third,out=map(Path,sys.argv[1:])
order=[
('joint-source-realization','BoxKernel BlockFubini ProductAgreement PhysicalMultilinear PhysicalLocal CommonBox CompactRealization HierarchyRealization CompactBounds CorrectedConsumer FullCorrectionReceiver'),
('occupied-native','ActualU2QuaternionicBasis ActualLinkedQuaternionic ActualLinkedWardMatrix'),
('occupied-car/src','NativePairIndex NativeTopOrientation NativeLinkedWedge NativeLinkedRaw NativeOccupiedCoefficient NativeCenteredPair'),
('occupied-integrated','ActualOccupiedIntegral ActualForwardRaw'),
('auxiliary-midpoint','NativeCAR432 MidpointCrossing432 NativeFlow432 MidpointFlow432 NativeAdjoint432 MidpointComplexGram432 ActualHeatHalfWord432 NativeHalfWordBinding432 NativeEndcaps432 MidpointEndcapReceiver432')
]
names={n for _,line in order for n in line.split()}
old=json.loads((root/'occupied-car/ORDER.json').read_text())
maps={n:'Step17Fourth.'+n for n in names}
for lib,ns in [(s16,'Step16Prep'),(s17,'Step17Packet'),(s18,'Step18Packet'),(sup,'Step17Supplement'),(third,'Step17Third')]:
 for p in (lib/ns).glob('*.olean'):
  if p.stem.startswith('Audit') or p.stem=='Combined':continue
  if p.stem in maps:raise Exception(f'Collision: {p.stem}')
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
 if folder=='occupied-car/src':
  for n in old:
   p=root/folder/'XuGap'/(n+'.lean');(out/'XuGap'/(n+'.lean')).write_text(remap(p.read_text()));stack.append('XuGap/'+n)
 for n in line.split():
  p=root/folder/(n+'.lean');(out/'Step17Fourth'/(n+'.lean')).write_text(remap(p.read_text()));stack.append('Step17Fourth/'+n)
(out/'Step17Fourth'/'AuditJointRealization.lean').write_text(remap((root/'joint-source-realization/Audit.lean').read_text()))
stack.append('Step17Fourth/AuditJointRealization')
(out/'Step17Fourth'/'Combined.lean').write_text(''.join('import Step17Fourth.'+n+'\n' for n in sorted(names)))
stack.append('Step17Fourth/Combined')
(out/'order.txt').write_text('\n'.join(stack)+'\n')
PY
cd "$project"
while IFS= read -r m; do
 echo "Replay $m"
 lake env bash -c 'export LEAN_PATH="$1/lib:$3:$4:$5:$6:$7:$8:$LEAN_PATH"; lean --root="$1/src" --trust=0 -Dlinter.unusedSimpArgs=false -o "$1/lib/$2.olean" "$1/src/$2.lean"' _ "$out" "$m" "$s16" "$s18" "$s17" "$sup" "$third" "$owner" > "$out/logs/${m##*/}.log" 2>&1 || { cat "$out/logs/${m##*/}.log"; exit 1; }
done < "$out/src/order.txt"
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
print(f'PASS: {len(names)} distinct fourth-lane declarations, standard axioms or axiom-free.')
PY
