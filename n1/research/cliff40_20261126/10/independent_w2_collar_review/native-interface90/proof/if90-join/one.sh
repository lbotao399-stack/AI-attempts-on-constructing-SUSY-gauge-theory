#!/bin/bash
set -eu
cd /tmp/c16-six.pPUqrn
d=if90-join; node=$1; legacy=$2; k=$3; n=${4:-125}
if [ "$n" = 125 ]; then a=10; b=8; else a=11; b=9; fi
r=${k:0:1}; s=${k:1:1}; t=${k:2:1}; i=${k:3:1}; j=${k:4:1}
lock=$d/.lock-$node-$k-$n
while ! mkdir "$lock" 2>/dev/null; do sleep 2; done
trap 'rmdir "$lock"' EXIT
ok=$d/.complete-$node-$legacy-$k-$n
if [ -f "$ok" ]; then exit 0; fi
export VECLIB_MAXIMUM_THREADS=1
${d}/near "native48_orbit_shell_sixth_4ax_input_$n.txt" "$a" 7 "if86-rank-$r-near.txt" "if87-rank-$s-near.txt" "if88-rank-$t-near.txt" "if89-x$i.txt" "if89-x$j.txt" "$d/$node.node" "$legacy" > "$d/$node-near$k-$n.csv"
${d}/det "native48_orbit_shell_sixth_detpayload_input_$n.txt" "$b" 1 "if86-rank-$r-det.txt" "if87-rank-$s-det.txt" "if88-rank-$t-det.txt" "if89-z$i$j.txt" "$d/$node.node" "$legacy" > "$d/$node-det$k-$n.csv"
touch "$ok"
