#!/bin/sh
# Build the Lean project tree from pinned sources.
#   sh formal/setup.sh DIRECTORY
# DIRECTORY gets: elan/ (Lean toolchain), upstream/ (pinned proof), project/ (upstream plus our changes).
# Mathlib comes from its public binary cache. Needs git, curl, python3 and about 15 GB.
set -e
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"; root=$(cd "$1" && pwd)
pin() { python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' "$here/upstream.json" "$1"; }
export ELAN_HOME="$root/elan" MATHLIB_CACHE_DIR="$root/cache" PATH="$root/elan/bin:$PATH"
if [ ! -x "$ELAN_HOME/bin/lake" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/v4.1.2/elan-init.sh -o "$root/elan-init.sh"
  sh "$root/elan-init.sh" -y --no-modify-path --default-toolchain "$(pin lean)"
fi
if [ ! -d "$root/upstream/.git" ]; then
  git clone -q "$(pin repository)" "$root/upstream"
  git -C "$root/upstream" -c advice.detachedHead=false checkout -q "$(pin commit)"
fi
if [ ! -d "$root/project" ]; then
  python3 -I "$here/port.py" assemble "$root/upstream" "$root/project"
  # `port.py save` finds the changes with git
  cp -r "$root/upstream/.git" "$root/project/.git"
fi
cd "$root/project"
[ "$(python3 -I -c 'import json; print([p["rev"] for p in json.load(open("lake-manifest.json"))["packages"] if p["name"]=="mathlib"][0])')" = "$(pin mathlib)" ]
lake exe cache get
