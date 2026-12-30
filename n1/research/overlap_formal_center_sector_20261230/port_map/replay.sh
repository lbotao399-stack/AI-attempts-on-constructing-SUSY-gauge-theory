#!/usr/bin/env bash
# Standalone: bash replay.sh /path/to/4.19/bin
# Source: add /path/to/4.32/bin REPO DONOR ASSEMBLED ASSEMBLED_DELTA
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# != 1 && $# != 6 ]]; then echo "supply 1 or 6 arguments" >&2; exit 2; fi
out=$(mktemp -d)
batch() {
    local prefix="$1" objects="$out/$2" ver="$2"
    mkdir -p "$objects"
    export LEAN_PATH="$objects"
    "$prefix/lean" --version | grep -F "version $ver,"
    for m in SectorClient Bank Orbit; do
        echo "lean -DwarningAsError=true -o OBJECTS/$m.olean $m.lean"
        "$prefix/lean" -DwarningAsError=true -o "$objects/$m.olean" "$m.lean" | tee "$objects/$m.log"
        python3 -I -B - "$m" "$objects" <<'PY'
import re,sys,pathlib
mod, path=sys.argv[1:]
src=pathlib.Path(mod+'.lean').read_text()
log=pathlib.Path(path,mod+'.log').read_text()
defs=re.findall(r"^theorem (\w+)",src,re.M)
if defs!=re.findall(r"^#print axioms (\w+)",src,re.M):
    raise ValueError("missing #print axioms or unexpected order")
if any(f"'Port1655.{d}'" not in log for d in defs):
    raise ValueError("missing axiom output")
for group in re.findall(r"depends on axioms: \[([^\]]*)\]",log):
    if set(group.split(", ")) - {"propext","Quot.sound","Classical.choice"}:
        raise ValueError(group)
print("PASS",mod,len(defs),"axiom reports")
PY
    done
    unset LEAN_PATH
}
batch "$1" 4.19.0
python3 -V
python3 -I -B exact.py
if [[ $# == 6 ]]; then
    batch "$2" 4.32.0
    export PATH="$2:$PATH"
    python3 -I -B source_audit.py "$3" "$4" "$5" "$6" --packages
    python3 -I -B registry/verify.py "$3"
    python3 -I -B source_client.py "$5" "$out/4.32.0" --core
    python3 -I -B source_client.py "$5" "$out/4.32.0"
    python3 -I -B source_client.py "$5" "$out/4.32.0" --delta "$6"
fi
