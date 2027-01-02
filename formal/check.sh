#!/bin/sh
# Compile modules of a tree made by setup.sh and report compiler failures.
#   sh formal/check.sh DIRECTORY MODULE...
exec python3 -I -B "$(dirname "$0")/compile.py" build "$@"
