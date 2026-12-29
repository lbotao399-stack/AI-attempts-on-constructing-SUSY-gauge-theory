#!/usr/bin/env bash
# Run under the pinned mass_gap_formal_20261227 Lake environment.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean --version | grep -F 'version 4.19.0'
(cd "$here" && sha256sum -c SHA256SUMS)
export LEAN_PATH="$tmp:$LEAN_PATH"
compile() {
  local root=$1 module=$2
  lean -j1 --trust=0 -R "$root" -o "$tmp/$module.olean" "$root/$module.lean" \
    >"$tmp/$module.report" 2>&1 || { cat "$tmp/$module.report" >&2; return 1; }
  cat "$tmp/$module.report"
  if grep -E 'warning:|error:|sorryAx|Lean.ofReduceBool|Lean.trustCompiler' "$tmp/$module.report"; then
    return 1
  fi
}
compile "$here/../overlap_e07_physical_scope_20261229" AssignmentTests
compile "$here" SummableTests
compile "$here" AssignmentLimit
compile "$here" DyadicWeights
compile "$here" SharpTests
compile "$here" MultiplierTests
compile "$here" Inspect
test "$(grep -c '^THEOREM' "$tmp/Inspect.report")" -eq 11
test "$(grep -c '^DEFINITION' "$tmp/Inspect.report")" -eq 3
