#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../../.." && pwd)
T="$ROOT/issue1655-review/step17-source-prep"; P="$ROOT/issue1655-review/step16-prep/owner/project"
export PATH="$ROOT/lean-tools/lean-4.32.0-linux/bin:$PATH"
cd "$P"
lake env bash -c 'export LEAN_PATH="$1:$2/occupied-marked-bridge/donor:$2/occupied-car/lib:$2/occupied-native:$2/occupied-orientation:$2/occupied-reference/lib:$2/occupied-reference:$2/occupied-marked-bridge/lib:$2/occupied-bilinear/lib:$2/occupied-bilinear:$2/bilinear:$2/occupied-integrated:$2/occupied-marked-bridge:$LEAN_PATH"; lean -j1 --trust=0 -DwarningAsError=true -R "$1" -o "$1/$3.olean" "$1/$3.lean"' _ "$D" "$T" "$1"
