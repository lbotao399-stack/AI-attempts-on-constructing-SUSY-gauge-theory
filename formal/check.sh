#!/bin/sh
# Compile modules of a tree made by setup.sh and print only the errors.
#   sh formal/check.sh DIRECTORY MODULE...
root=$(cd "$1" && pwd); shift
export ELAN_HOME="$root/elan" PATH="$root/elan/bin:$PATH" LEAN_NUM_THREADS="${THREADS:-64}"
cd "$root/project" && lake build "$@" 2>&1 | awk '
  /^(error|info: .*axioms)/ {n=12}
  /^(✔|⚠|ℹ|warning)/ {n=0}
  n>0 {print substr($0,1,280); n--}
  /Build completed/ {print}'
