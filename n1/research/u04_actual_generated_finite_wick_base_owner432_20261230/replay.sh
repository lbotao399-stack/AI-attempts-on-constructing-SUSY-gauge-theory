#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
: "${BASE_BUNDLE:?Set BASE_BUNDLE to reviewed PR2078 portable source}"
: "${WINDOW_BUNDLE:?Set WINDOW_BUNDLE to reviewed PR2085 portable source}"
: "${OWNER_BUNDLE:?Set OWNER_BUNDLE to reviewed PR2094 portable source}"
: "${WICK_BUNDLE:?Set WICK_BUNDLE to reviewed PR2104 portable source}"
: "${LEAN_BIN:?Set LEAN_BIN to pinned Lean4.32.0}"
: "${MATHLIB_PROJECT:?Set MATHLIB_PROJECT to populated pinned Mathlib project}"
test "$(sha256sum "$BASE_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "3ed45c6dd9d3e44721da0059db0a2e53a86fc36967326f79cdcd9dc481532d79"
test "$(sha256sum "$WINDOW_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "653995d8ff951acbe7893bb717f43c499a3e3395092dff05c0595472c49f3e19"
test "$(sha256sum "$OWNER_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "3dce42b127f25e0cec11bbf2f02a31c37063a263309df52fa579b5e64e3a10b3"
test "$(sha256sum "$WICK_BUNDLE/SOURCE_MANIFEST.json"|cut -d' ' -f1)" = "a7a68b20960fcdb21b8c507629a4385328a1cb18e25f878ed8c6da5753271669"
test "$("$LEAN_BIN" --githash)" = "8c9756b28d64dab099da31a4c09229a9e6a2ef35"
test "$(git -C "$MATHLIB_PROJECT/.lake/packages/mathlib" rev-parse HEAD)" = "81a5d257c8e410db227a6665ed08f64fea08e997"
export BASE_BUNDLE WINDOW_BUNDLE OWNER_BUNDLE WICK_BUNDLE LEAN_BIN MATHLIB_PROJECT
python3 - "$ROOT" "$BASE_BUNDLE" "$WINDOW_BUNDLE" "$OWNER_BUNDLE" "$WICK_BUNDLE" <<'VERIFY'
from pathlib import Path
import json,hashlib,sys
root,base,win,own,wick=map(Path,sys.argv[1:])
seen=set()
for b in (base,win,own,wick,root):
    m=json.loads((b/'SOURCE_MANIFEST.json').read_text())
    assert (b/'ORDER.txt').read_text().splitlines()==m['ordered_modules']
    for module in m['ordered_modules']:
        v=m['all_sources'][module]
        assert module not in seen
        assert all(i.startswith('Mathlib.') or i in seen for i in v['imports']),module
        assert hashlib.sha256((b/v['source']).read_bytes()).hexdigest()==v['sha256'],module
        if 'log' in v:
            assert hashlib.sha256((b/v['log']).read_bytes()).hexdigest()==v['log_sha256'],module
        seen.add(module)
print(f"Verified exact base+window+owner+Wick+generated source delta sources and topology, total {len(seen)} modules.")
VERIFY
if [ ! -f "$BASE_BUNDLE/.replay/OriginalActualFullIncidentNativeCombined432.olean" ]; then
    (cd "$BASE_BUNDLE"; bash replay.sh)
fi
if [ ! -f "$WINDOW_BUNDLE/.replay/OriginalActualSelectedCovarianceDerived851.olean" ]; then
    (cd "$WINDOW_BUNDLE"; bash replay.sh)
fi
if [ ! -f "$OWNER_BUNDLE/.replay/OriginalActualCenteredCellLabelCount851.olean" ]; then
    (cd "$OWNER_BUNDLE"; bash replay.sh)
fi
if [ ! -f "$WICK_BUNDLE/.replay/OriginalActualWickRecordCoverage851.olean" ]; then
    (cd "$WICK_BUNDLE"; bash replay.sh)
fi
BUILD="$ROOT/.replay"; mkdir -p "$BUILD/logs"
LIBS="$(printf '%s:' "$MATHLIB_PROJECT"/.lake/packages/*/.lake/build/lib/lean)"
export LEAN_PATH="$BUILD:$ROOT:$WICK_BUNDLE/.replay:$WICK_BUNDLE:$OWNER_BUNDLE/.replay:$OWNER_BUNDLE:$WINDOW_BUNDLE/.replay:$WINDOW_BUNDLE:$BASE_BUNDLE/.replay:$BASE_BUNDLE:$LIBS"
while IFS= read -r module; do
    test -n "$module" || continue
    rel="${module//./\/}"
    mkdir -p "$BUILD/$(dirname "$rel")"
    "$LEAN_BIN" -j1 --trust=0 -DwarningAsError=true --root="$ROOT" -o "$BUILD/$rel.olean" "$ROOT/$rel.lean" >"$BUILD/logs/$module.log" 2>&1 || { cat "$BUILD/logs/$module.log"; exit 1; }
    if grep -E 'sorryAx|error:|warning:' "$BUILD/logs/$module.log"; then exit 1; fi
    printf 'PASS %s\n' "$module"
done <"$ROOT/ORDER.txt"
