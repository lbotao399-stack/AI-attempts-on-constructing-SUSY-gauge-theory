#!/bin/sh
set -eu
for f in *.jsonl.txt *.log.txt *.sha256.txt; do cp "$f" "${f%.txt}"; done
shasum -a 256 -c original-manifest.txt
