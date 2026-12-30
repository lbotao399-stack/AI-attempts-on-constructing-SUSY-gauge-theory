#!/usr/bin/env bash
# Replay original reviewed sources in one isolated import namespace.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?owner project}" && pwd)
step16=$(cd "${2:?Step16 replay lib}" && pwd)
step18=$(cd "${3:?Step18 replay lib}" && pwd)
output=${4:-$(mktemp -d /tmp/step17-source.XXXXXX)}
mkdir -p "$output"/{src/Step17Packet,lib/Step17Packet,logs}
output=$(cd "$output" && pwd)
test -f "$step16/Step16Prep/Partition.olean"
test -f "$step18/Step18Packet/PhysicalCompactReconstruction.olean"
modules=(ActualBilinearBasis ActualBilinearCorrelation ActualPairContact ScalarSubset ProductWords ProductCorrection ProductReflectionReindex ProductPSD ScalarExponentFactor FiniteTargetTranslation FiniteSignedBerezin FiniteTargetMajorana FiniteTargetExpectation FiniteTargetCorrelation CanonicalTranslationLimit SharedRPBinding)
python3 -I -B - "$root" "$step18" "$output/src/Step17Packet" "${modules[@]}" <<'PY'
import sys
from pathlib import Path
root,step18,out=map(Path,sys.argv[1:4])
names=sys.argv[4:]
donors={p.stem for p in (step18/'Step18Packet').glob('*.olean')}
for n in names:
    matches=[p for d in (('translation-review/replay',) if n=='SharedRPBinding' else ('bilinear','subset','translation')) if (p:=root/d/(n+'.lean')).is_file()]
    assert len(matches)==1,(n,matches)
    src=matches[0].read_text()
    lines=[]
    for line in src.splitlines(keepends=True):
        if line.startswith('import '):
            dep=line.strip().split()[1]
            if dep in names: line=line.replace('import ','import Step17Packet.',1)
            elif dep in donors: line=line.replace('import ','import Step18Packet.',1)
        lines.append(line)
    (out/(n+'.lean')).write_text(''.join(lines))
audit=''.join('import Step17Packet.'+n+'\n' for n in names)
(out/'AuditAll.lean').write_text(audit+'\n#check Step17Prep.Finite.latticeCorrelation_unit_covariant\n#check Step17Prep.TranslationData.hierarchy_invariant\n#check Step17Prep.Product.actualProductPSD_ofExponent\n#check Step17IndependentReview.sharedCompactRP\n')
PY
cd "$project"
for m in "${modules[@]}" AuditAll; do
  printf 'Replay %s\n' "$m"
  lake env bash -c 'export LEAN_PATH="$1/lib:$3:$4:$LEAN_PATH"; lean --root="$1/src" -o "$1/lib/Step17Packet/$2.olean" "$1/src/Step17Packet/$2.lean"' _ "$output" "$m" "$step16" "$step18" > "$output/logs/$m.log" 2>&1 || { cat "$output/logs/$m.log"; exit 1; }
done
python3 -I -B - "$output/logs" <<'PY'
import re,sys
from pathlib import Path
names=set()
for p in sorted(Path(sys.argv[1]).glob('*.log')):
    s=p.read_text()
    assert 'error:' not in s and 'sorryAx' not in s, p
    checks=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s)
    for n,a in checks:
      assert set(x.strip() for x in a.split(',')) <= {'propext','Classical.choice','Quot.sound'},(p,n,a)
    free=re.findall(r"'([^']+)' does not depend on any axioms",s)
    names.update(n for n,_ in checks); names.update(free)
    print(p.name,len(checks)+len(free))
print(f'PASS: {len(names)} distinct declarations audited, standard axioms only.')
PY
