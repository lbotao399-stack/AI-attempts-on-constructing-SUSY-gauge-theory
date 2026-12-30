#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
: "${LEAN_BIN:?Set LEAN_BIN to the Lean 4.32.0 executable}"
: "${MATHLIB_PROJECT:?Set MATHLIB_PROJECT to a populated Lake project with the pinned Mathlib checkout and compiled dependency cache}"
EXPECTED_LEAN="8c9756b28d64dab099da31a4c09229a9e6a2ef35"
EXPECTED_MATHLIB="81a5d257c8e410db227a6665ed08f64fea08e997"
test "$("$LEAN_BIN" --githash)" = "$EXPECTED_LEAN"
test "$(git -C "$MATHLIB_PROJECT/.lake/packages/mathlib" rev-parse HEAD)" = "$EXPECTED_MATHLIB"
python3 - "$ROOT" <<'PY'
from pathlib import Path
import hashlib,json,sys
root=Path(sys.argv[1])
m=json.loads((root/'SOURCE_MANIFEST.json').read_text())
for module,v in m['all_sources'].items():
    actual=hashlib.sha256((root/v['source']).read_bytes()).hexdigest()
    if actual!=v['sha256']:
        raise SystemExit(f'source checksum mismatch: {module}')
print(f"Verified {len(m['all_sources'])} exact source checksums.")
PY
BUILD="$ROOT/.replay"
mkdir -p "$BUILD" "$BUILD/logs"
LIBS="$(printf '%s:' "$MATHLIB_PROJECT"/.lake/packages/*/.lake/build/lib/lean)"
export LEAN_PATH="$BUILD:$ROOT:$LIBS"
while IFS= read -r module; do
    test -n "$module" || continue
    rel="${module//./\/}"
    mkdir -p "$BUILD/$(dirname "$rel")"
    "$LEAN_BIN" -j1 --trust=0 -DwarningAsError=true --root="$ROOT" \
        -o "$BUILD/$rel.olean" "$ROOT/$rel.lean" \
        > "$BUILD/logs/$module.log" 2>&1 || { cat "$BUILD/logs/$module.log"; exit 1; }
    if grep -E 'sorryAx|error:|warning:' "$BUILD/logs/$module.log"; then
        echo "Unexpected axiom/error/warning in $module" >&2; exit 1
    fi
    printf 'PASS %s\n' "$module"
done < "$ROOT/ORDER.txt"
FINAL="$BUILD/logs/OriginalActualFullIncidentNativeCombined432.log"
test "$(grep -c 'depends on axioms:' "$FINAL")" -eq 75
printf '\nPASS exact final combined theorem: 75 standard axiom reports.\n'
