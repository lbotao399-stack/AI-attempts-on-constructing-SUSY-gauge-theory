#!/bin/sh
# Compile one module whose imports are already compiled; faster than check.sh while editing.
#   sh formal/one.sh DIRECTORY MODULE
root=$(cd "$1" && pwd); f=$(echo "$2" | tr . /)
export ELAN_HOME="$root/elan" PATH="$root/elan/bin:$PATH"
cd "$root/project" && mkdir -p ".lake/build/lib/lean/$(dirname "$f")"
LEAN_PATH=$(lake env printenv LEAN_PATH) timeout "${T:-110}" lean -o ".lake/build/lib/lean/$f.olean" "$f.lean" 2>&1 | awk '
  /error|axioms|sorry/ {n=26}
  /warning/ && !/sorry/ {n=0}
  n>0 {print substr($0,1,420); n--}' | head -"${H:-90}"
ls ".lake/build/lib/lean/$f.olean"
