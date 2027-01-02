#!/bin/sh
# Compile one module whose imports are ready. T limits seconds, H limits output lines.
#   sh formal/one.sh DIRECTORY MODULE
exec python3 -I -B "$(dirname "$0")/compile.py" one "$@"
