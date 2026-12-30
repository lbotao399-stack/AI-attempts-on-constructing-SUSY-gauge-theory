#!/bin/bash
cd "$(dirname "$0")"
while read d L mdl a s o; do ./guard.sh $o f2toy.py $d $L $mdl $a $s; echo "$o $(grep GUARD $o.err | tr '\n' ' ')"; done <<'LIST'
2 16 noise 0.01 3 r2_noise01
2 16 flux:1 0 3 r2_flux1
2 16 flux:2 0 3 r2_flux2
2 16 lump:1:4 0.005 3 r2_lump
2 8 smooth 0.02 3 r2_sm8
2 16 smooth 0.02 3 r2_sm16
2 24 smooth 0.02 3 r2_sm24
2 16 noise 0.05 3 r2_noise05
LIST
