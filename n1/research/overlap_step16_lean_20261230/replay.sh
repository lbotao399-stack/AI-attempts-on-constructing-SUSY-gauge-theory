#!/usr/bin/env bash
# Replay in an already assembled pinned owner project, with required Mathlib
# modules and Paper.Target compiled. See TARGET-BUILD.md for precise scope.
set -euo pipefail
packet=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?usage: replay.sh /path/to/assembled-owner-project [output-dir]}" && pwd)
output=${2:-$(mktemp -d /tmp/step16-replay.XXXXXX)}
mkdir -p "$output"
output=$(cd "$output" && pwd)
mkdir -p "$output/src/Step16Prep" "$output/lib/Step16Prep" "$output/logs"
# Only import headers referring to other own modules are renamed.
# Preserve exact source files in the archive; compile transformed copies.
python3 -I -B - "$packet" "$output/src/Step16Prep" <<'PY'
from pathlib import Path
import sys
p,out=map(Path,sys.argv[1:])
all_sources=sorted(p.rglob('*.lean'))
names={f.stem for f in all_sources}
assert len(names)==len(all_sources)
for f in all_sources:
    lines=[]
    for line in f.read_text().splitlines(keepends=True):
        if line.startswith('import ') and line.strip().split()[1] in names:
            line=line.replace('import ','import Step16Prep.',1)
        lines.append(line)
    (out/f.name).write_text(''.join(lines))
PY
cd "$project"
for m in TemperedLimit ContactTaylor CoverRemainder ContactFourier TaylorRemainder SourceContact LatticeWeight Partition FourierCoefficients TorusReconstruction DiagonalSequence TargetRegularity TargetContacts TargetLimit TargetCanonicalLimit; do
  echo "Replaying $m"
  lake env bash -c 'export LEAN_PATH="$1/lib:$LEAN_PATH"; lean --root="$1/src" -o "$1/lib/Step16Prep/$2.olean" "$1/src/Step16Prep/$2.lean"' _ "$output" "$m" > "$output/logs/$m.log" 2>&1 || { cat "$output/logs/$m.log"; exit 1; }
done
python3 -I -B - "$output/logs" <<'PY'
import re,sys
from pathlib import Path
all_names=[]
for p in sorted(Path(sys.argv[1]).glob('*.log')):
    reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",p.read_text())
    for name,axiom in reports:
        assert set(x.strip() for x in axiom.split(',')) <= {'propext','Classical.choice','Quot.sound'}, (name,axiom)
    all_names.extend(name for name,_ in reports)
    print(p.name, len(reports))
assert len(all_names)==148 and len(set(all_names))==148, (len(all_names),len(set(all_names)))
print('PASS: 148 distinct declarations; only the three standard axioms.')
PY
echo "Replay output $output"
