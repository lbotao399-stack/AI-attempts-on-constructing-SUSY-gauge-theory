#!/usr/bin/env bash
# Exact lake-env path received 2026-12-30 after owner dependency replay.
# Do not invoke Lake concurrently; no source or dependency build change.
P=${1:?issue1655-review path}
W=$(dirname "$P")
PK="$P/flat-assembled/.lake/packages"
out=""
for pkg in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do
  out="$out$PK/$pkg/.lake/build/lib/lean:"
done
printf '%s%s:%s\n' "$out" "$P/step16-prep/owner/project/.lake/build/lib/lean" "$W/lean-tools/lean-4.32.0-linux/lib/lean"
