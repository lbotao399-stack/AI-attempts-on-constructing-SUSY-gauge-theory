# Exact strict original U01 Pfaffian order and normalization bridge
Source OriginalActualU01OrderedPfaffianRelabel432.lean, SHA256 9d515cf45c94ce25f2a6011648fb32005427a15a5cb9715806a41d01bfb9e12e. Actual original U01 import XuGap/ActualFiniteSU2OverlapU01.lean, exact path and checksum:
545fee8f3c05e5e6afa24d576624ed92a92d0d57e4bc66e92ec02bee4ef10bb4  b1-native432/XuGap/ActualFiniteSU2OverlapU01.lean
This same U01 original source is B1's strict4.32 port already used by U13 physical grouped source. Same compiler 8c9756... Mathlib 81a5d257..., trust0 warningAsError j1. To avoid long shared full Mathlib import, signed paired permutation sum definition is the exact literal specialized author Paper/pfaffian body with IDENTICAL sign and pair factors, rather than importing Paper's large header. This exact source imports original U01 itself and proves its actual pfaffianOrdered equality.
Command:
P=/path/to/pinned/project
LEAN_PATH="/path/to/native-U01-imports:$(printf '%s:' "$P"/.lake/packages/*/.lake/build/lib/lean)" /path/to/lean-4.32/bin/lean --stdin -t 0 -j 1 -DwarningAsError=true
Feed exact source via stdin. Tool session72982 completed exit0. Observed exact output:
'U08OrigOrder.pairOrder_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'U08OrigOrder.pairOrder_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'U08OrigOrder.ordered_normalization' depends on axioms: [propext, Classical.choice, Quot.sound]
True pairOrder maps (i,false) to 2i and (i,true) to 2i+1; actual original orderedWord modular positions never wrap, cardinal equality relabel uses an exact Fin dependent product bijection; permutation sign invariant under its conjugation. Includes N=0 exact empty polynomial. Combined with independently strict native exact author paired normalization count6b62b459 (2^r r!), this binds the actual U01 physical pfaffianOrdered to normalized Paper.pfaffian used in d6a8a321, by identical literal definitions (not a separate choice of Pfaffian phase). No spectral/grouped asymptotic supplier from finite algebra alone.