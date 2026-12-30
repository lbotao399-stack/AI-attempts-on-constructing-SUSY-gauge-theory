#!/usr/bin/env bash
# Replay original files with only own-import namespace remapping.
set -euo pipefail
packet=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?usage: replay.sh /path/to/assembled-owner-project output-dir /path/to/Step16-replay/lib}" && pwd)
output=${2:-$(mktemp -d /tmp/step18-replay.XXXXXX)}
mkdir -p "$output"; output=$(cd "$output" && pwd)
step16lib=$(cd "${3:?third argument must be the verified #2060 replay lib directory}" && pwd)
test -f "$step16lib/Step16Prep/Partition.olean"
mkdir -p "$output/src/Step18Packet" "$output/lib/Step18Packet" "$output/logs"
modules=(RPLimit ScalarCorrection CanonicalWords GradedPhases SourceGram CompactCore CompactTensor SchwartzTensor CompactCutoff CutoffConvergence ActualRPLimit HilbertCore VacuumNormalization CanonicalCompletion SchwartzGramContinuity CompactGramLimit CanonicalOSFlow ActualWordFlow CanonicalSourceFlow ActualReconstruction ActualCompactRPLimit SourceComparisonTail Step16CompactBinding ActualCompactReconstruction TargetReflection TargetReflectionInvolution SchwartzTranslationContinuity HierarchyTranslationLaws PhysicalCompactReconstruction AuditFull)
python3 -I -B - "$packet" "$output/src/Step18Packet" "${modules[@]}" <<'PY'
from pathlib import Path
import sys
p,out=map(Path,sys.argv[1:3])
names=set(sys.argv[3:])
for name in names:
    matches=list(p.glob(name+'.lean'))+list(p.glob('words/'+name+'.lean'))+list(p.glob('hilbert/'+name+'.lean'))+list(p.glob('semigroup/'+name+'.lean'))
    assert len(matches)==1,(name,matches)
    lines=[]
    for line in matches[0].read_text().splitlines(keepends=True):
        if line.startswith('import ') and line.strip().split()[1] in names:
            line=line.replace('import ','import Step18Packet.',1)
        lines.append(line)
    (out/(name+'.lean')).write_text(''.join(lines))
PY
cd "$project"
for m in "${modules[@]}"; do
  echo "Replaying $m"
  lake env bash -c 'export LEAN_PATH="$1/lib:$3:$LEAN_PATH"; lean --root="$1/src" -o "$1/lib/Step18Packet/$2.olean" "$1/src/Step18Packet/$2.lean"' _ "$output" "$m" "$step16lib" > "$output/logs/$m.log" 2>&1 || { cat "$output/logs/$m.log"; exit 1; }
done
python3 -I -B - "$output/logs" <<'PY'
import re,sys
from pathlib import Path
all_names=set()
for p in sorted(Path(sys.argv[1]).glob('*.log')):
    reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",p.read_text())
    for name,axiom in reports:
        assert set(x.strip() for x in axiom.split(',')) <= {'propext','Classical.choice','Quot.sound'}, (name,axiom)
        all_names.add(name)
    no_axioms=re.findall(r"'([^']+)' does not depend on any axioms",p.read_text())
    all_names.update(no_axioms)
    print(p.name, len(reports)+len(no_axioms))
assert 'Step18Prep.reconstructPhysicalCompact' in all_names
print(f'PASS: {len(all_names)} distinct declarations audited; only standard axioms.')
PY
echo "Replay output $output"
