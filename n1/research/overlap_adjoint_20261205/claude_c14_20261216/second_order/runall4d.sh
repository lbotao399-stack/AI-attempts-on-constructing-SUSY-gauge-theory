#!/bin/bash
cd "$(dirname "$0")"
while read d L mdl a s o; do ./guard.sh $o f2toy.py $d $L $mdl $a $s; echo "$o $(grep GUARD $o.err | tr '\n' ' ')"; done <<'LIST'
4 4 noise 0.003 5 r4_noise003
4 4 smooth 0.005 5 r4_smooth005
4 4 noise 0.02 5 r4_noise02
4 4 flux:1 0 5 r4_flux1
LIST
