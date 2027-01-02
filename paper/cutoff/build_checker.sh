#!/usr/bin/env bash
# Build the second checker on top of a completed paper/ward/build_checker.sh build.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dest=${1:?give the Ward checker directory}
cd "$dest/build"
cmp "$here/../ward/ReplayClosure.lean" ReplayClosure.lean
patch -s -o ReplayCutoff.lean ReplayClosure.lean < "$here/closure.patch"
cp lakefile.toml cutoff.toml
cat >>cutoff.toml <<'LAKE'
[[lean_exe]]
name = "cutoffReplay"
root = "ReplayCutoff"
supportInterpreter = true
LAKE
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.32.0,'
lake -f cutoff.toml build cutoffReplay
