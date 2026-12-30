#!/usr/bin/env bash
# Usage: bash paper/ward/build_checker.sh BUILD_DIR /path/to/project/.lake/packages/batteries
# One compatibility build, using the 4.32.0 toolchain already on PATH.
# Upstream lean4lean pins 4.32.2. Only the Lake package description is replaced.
set -euo pipefail
dest=${1:?give a build directory}
batteries=${2:?give the Batteries checkout from the project}
checker=779c51fdea49c57c60f8039703605faae126b17f
batt=023ce7d62a0531e22a5331e20b587817a80d49ff
export LEAN_NUM_THREADS=1
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p "$dest"
if [[ ! -d "$dest/lean4lean/.git" ]]; then
  git clone --no-checkout --single-branch --branch master https://github.com/digama0/lean4lean.git "$dest/lean4lean"
fi
git -C "$dest/lean4lean" merge-base --is-ancestor "$checker" origin/master
git -C "$dest/lean4lean" show "$checker":lean-toolchain | grep -Fx leanprover/lean4:v4.32.2
git -C "$batteries" show "$batt":lean-toolchain | grep -Fx leanprover/lean4:v4.32.0
mkdir "$dest/build"
mkdir "$dest/build/batteries"
git -C "$dest/lean4lean" archive "$checker" LICENSE Lean4Lean Lean4Lean.lean Main.lean | tar -xf - -C "$dest/build"
git -C "$batteries" archive "$batt" | tar -xf - -C "$dest/build/batteries"
cp "$(dirname "$0")/ReplayClosure.lean" "$dest/build/"
cd "$dest/build"
printf 'leanprover/lean4:v4.32.0\n' > lean-toolchain
lean --version | grep -F 'version 4.32.0,'
cat > lakefile.toml <<'LAKE'
name = "lean4lean"
[[require]]
name = "batteries"
path = "batteries"
[[lean_lib]]
name = "Lean4Lean"
[[lean_exe]]
name = "lean4lean"
root = "Main"
supportInterpreter = true
[[lean_exe]]
name = "wardReplay"
root = "ReplayClosure"
supportInterpreter = true
LAKE
lake build lean4lean wardReplay
