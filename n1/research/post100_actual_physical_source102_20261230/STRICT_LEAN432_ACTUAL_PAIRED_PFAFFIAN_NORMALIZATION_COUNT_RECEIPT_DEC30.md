# Strict Lean 4.32 native paired permutation normalization
Source OriginalActualPairedPfaffianNormalizationCount432.lean, SHA256 6b62b459ef6642425cb27d861daf085b56c606c213f4e44aa7b68da3d9d44333. Same exact 4.32 compiler 8c9756... and Mathlib pin81a5d257c8e410db227a6665ed08f64fea08e997. To avoid shared full Mathlib import stall this source copies EXACT literal body of pinned author Paper/pairing and Paper/pfaffian specialized to paired index, with minimal listed imports; no changed numerical formula. Its signedPairSum and pairedJ are verbatim same defining expressions as Paper/pfaffian and Paper/pairing at identical type/order. Original pinned Paper/Pfaffian.lean SHA256 6a4fa9533270921637a512f8dc21400a14d56b4d6e41a8f91a89e429e17c8cbd.
Command used exact stdin via
P=/path/to/pinned/project
LEAN_PATH="$(printf '%s:' "$P"/.lake/packages/*/.lake/build/lib/lean)" /path/to/lean-4.32/bin/lean --stdin -t 0 -j 1 -DwarningAsError=true
Tool session94360 completed exit0. Captured exact output:
'U08Norm.mkBlocked_bij' depends on axioms: [propext, Classical.choice, Quot.sound]
'U08Norm.blocked_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'U08Norm.blocked_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'U08Norm.pf_pair_count' depends on axioms: [propext, Classical.choice, Quot.sound]
Actual complete signed permutation sum of paired J equals 2^(card ι)·(card ι)! exactly, from generated bijection of all pair-preserving microscopic permutations to a block permutation and independent Bool flips. Invalid slot pairing contributes zero; valid flips cancel their signs with skew J, whole pair permutation sign positive. Includes empty case. Not an assumption of factorial normalization. Separate actual original U01 relabel replay pending. No full native spectral/physical cap claim.