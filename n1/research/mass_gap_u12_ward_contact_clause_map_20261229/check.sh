#!/bin/sh
# Compare the cited files with the blobs in sources.txt.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../.."
while read -r blob path; do
    test "$(git hash-object "$path")" = "$blob" || { echo "changed: $path"; exit 1; }
done < "$here/sources.txt"
echo "all sources match"
