# Exact Lean 4.32.0 actual rectangular paired Pfaffian finite source
Source OriginalActualRectangularPairedPfaffian432.lean, SHA256 80047cfe3adec961729fc2122eb2855283e6404066d6528c66f39dbe694cb1fe (printf exact saved source bytes through sha256sum).
Compiler 4.32.0 commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35. Mathlib actual HEAD 81a5d257c8e410db227a6665ed08f64fea08e997. Imports original actual author Paper/Pfaffian.lean SHA256 6a4fa9533270921637a512f8dc21400a14d56b4d6e41a8f91a89e429e17c8cbd in shared exact author workspace.
Command used read-only source stdin (no generated files necessary):
P=/path/to/pinned/project
LEAN_PATH="$P/.lake/build/lib/lean:$(printf '%s:' "$P"/.lake/packages/*/.lake/build/lib/lean)" /path/to/lean-4.32/bin/lean --stdin -t 0 -j 1 -DwarningAsError=true
Feed exact source, followed by newline. The strict replay completed exit 0, observed output (captured transcript):
'U08Rect.weighted_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'U08Rect.weighted_pair_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'U08Rect.valid_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'U08Rect.rect_weighted_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'U08Rect.rect_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'U08Rect.rect_pf' depends on axioms: [propext, Classical.choice, Quot.sound]

Scope: original **unnormalized** Paper.pfaffian on an actual rectangular row matrix B, exact expanded determinant formula, noninjective microscopic row choices eliminated by identical rows before absolute, non-paired choices eliminated by true skew block zero. Valid physical paired choices have exact flip sign cancel with determinant row reorder, retaining one actual mode weight per pair. Square case weighted pairing is actual diagonal congruence, exact normalization factor original Pf(J), not an omitted multiplicity. No quaternionic spectral binding or integrated physical source proof from this finite artifact alone; next mode-subset grouping proof under strict verification.