#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?owner project}" && pwd)
step16=$(cd "${2:?Step16 replay lib}" && pwd)
step18=$(cd "${3:?Step18 replay lib}" && pwd)
output=$(cd "${4:?combined replay output}" && pwd)
python3 -I -B - "$root/translation/Audit.lean" "$output/src/Step17Packet/AuditTranslation.lean" <<'PY'
from pathlib import Path
import sys
p,q=map(Path,sys.argv[1:])
q.write_text(''.join(l.replace('import ','import Step17Packet.',1) if l.startswith('import ') else l for l in p.read_text().splitlines(keepends=True)))
PY
cd "$project"
lake env bash -c 'export LEAN_PATH="$1/lib:$2:$3:$LEAN_PATH"; lean --root="$1/src" -o "$1/lib/Step17Packet/AuditTranslation.olean" "$1/src/Step17Packet/AuditTranslation.lean"' _ "$output" "$step16" "$step18" > "$output/logs/AuditTranslation.log" 2>&1 || { cat "$output/logs/AuditTranslation.log"; exit 1; }
python3 -I -B - "$output/logs" <<'PY'
import re,sys
from pathlib import Path
names=set();counts={}
for p in sorted(Path(sys.argv[1]).glob('*.log')):
 s=p.read_text()
 assert 'error:' not in s and 'sorryAx' not in s,p
 a=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s)
 for name,ax in a: assert set(x.strip() for x in ax.split(',')) <= {'propext','Classical.choice','Quot.sound'},(name,ax)
 free=re.findall(r"'([^']+)' does not depend on any axioms",s)
 names.update(n for n,_ in a);names.update(free)
 counts[p.name]=len(a)+len(free)
assert counts['AuditTranslation.log']==80,counts
for n in sorted(counts): print(n,counts[n])
print(f'PASS: {len(names)} distinct declarations, all standard axioms or axiom-free.')
PY
