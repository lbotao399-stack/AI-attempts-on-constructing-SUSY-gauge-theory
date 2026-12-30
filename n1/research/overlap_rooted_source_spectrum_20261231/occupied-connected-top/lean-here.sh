#!/bin/bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
W=$HERE/../occupied-bilinear
B=$HERE/../bilinear
export PATH="$(cd "$ROOT/.." && pwd)/lean-tools/lean-4.32.0-linux/bin:$PATH"
cd "$ROOT/step16-prep/owner/project"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; lean "$@"' sh "$HERE/donor:$HERE/../occupied-car/lib:$HERE/../occupied-native:$HERE/../occupied-orientation:$HERE/../occupied-reference/lib:$HERE/../occupied-reference:$HERE/lib:$W/lib:$W:$B:$HERE/../occupied-integrated:$HERE/../occupied-marked-bridge/donor:$HERE/../occupied-marked-bridge:$HERE" "$@"
