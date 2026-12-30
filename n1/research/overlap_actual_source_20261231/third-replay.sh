#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?owner project}" && pwd)
s16=$(cd "${2:?Step16 lib}" && pwd)
s18=$(cd "${3:?Step18 lib}" && pwd)
s17=$(cd "${4:?first Step17 lib}" && pwd)
sup=$(cd "${5:?supplement lib}" && pwd)
owner=$(cd "${6:?selected owner lib}" && pwd)
out=${7:-$(mktemp -d /tmp/step17-third.XXXXXX)}
mkdir -p "$out"/src/{Step17Third,XuGap} "$out"/lib/{Step17Third,XuGap} "$out"/logs
out=$(cd "$out" && pwd)
python3 -I -B - "$root" "$s16" "$s17" "$s18" "$sup" "$out/src" <<'PY'
import sys
from pathlib import Path
root,s16,s17,s18,sup,out=map(Path,sys.argv[1:])
order={
'joint-density':'HalfDensity ProductBinding GramLinearity JointPSD CoeffLinearity CoeffBounds',
'joint-density-port':'FlatFourierDensity PhysicalDensity DensityConsumers',
'source-jet-modulus':'CompactJetBounds ProductTelescope SourceLocalModulus CompactRestriction ActualSourceLinearity CompactConnectedReceiver CompactProductPSD',
'occupied-reference':'ActualKernelReindex ActualLinkedSupport',
'occupied-orientation':'ActualBerezinOrientation FlatGaussianOrdered ActualOrderedWordBinding ActualLinkedIntegral'
}
names={n for line in order.values() for n in line.split()}
maps={n:'Step17Third.'+n for n in names}
for lib,ns in [(s16,'Step16Prep'),(s17,'Step17Packet'),(s18,'Step18Packet'),(sup,'Step17Supplement')]:
 for p in (lib/ns).glob('*.olean'):
  if p.stem in maps: raise Exception(f'Name collision {p.stem}')
  maps[p.stem]=ns+'.'+p.stem
def remap(src):
 lines=[]
 for l in src.splitlines(keepends=True):
  if l.startswith('import '):
   d=l.strip().split()[1]
   if d in maps:l=l.replace('import '+d,'import '+maps[d],1)
  lines.append(l)
 return ''.join(lines)
for folder,line in order.items():
 for n in line.split():(out/'Step17Third'/(n+'.lean')).write_text(remap((root/folder/(n+'.lean')).read_text()))
for folder,n in [('joint-density','AuditJointDensity'),('joint-density-port','AuditDensityPort')]:
 (out/'Step17Third'/(n+'.lean')).write_text(remap((root/folder/'Audit.lean').read_text()))
base=['ActualSU2HaarU01','ActualFiniteSU2OverlapU01','ActualU1GaugeAdmissionU01']
for n in base:
 src=root/'occupied-reference'/'src'/'XuGap'/(n+'.lean');(out/'XuGap'/(n+'.lean')).write_bytes(src.read_bytes())
(out/'Step17Third'/'Combined.lean').write_text(''.join('import Step17Third.'+n+'\n' for n in sorted(names))+'\n#check Step17Prep.JointDensity.Port.productDensity\n')
(out/'order.txt').write_text('\n'.join('XuGap/'+n for n in base)+'\n'+'\n'.join('Step17Third/'+n for line in order.values() for n in line.split())+'\nStep17Third/AuditJointDensity\nStep17Third/AuditDensityPort\nStep17Third/Combined\n')
PY
cd "$project"
while IFS= read -r m; do
 echo "Replay $m"
 lake env bash -c 'export LEAN_PATH="$1/lib:$3:$4:$5:$6:$7:$LEAN_PATH"; lean --root="$1/src" -o "$1/lib/$2.olean" "$1/src/$2.lean"' _ "$out" "$m" "$s16" "$s18" "$s17" "$sup" "$owner" > "$out/logs/${m##*/}.log" 2>&1 || { cat "$out/logs/${m##*/}.log"; exit 1; }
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
print(f'PASS: {len(names)} distinct third-lane declarations, standard axioms or axiom-free.')
PY
