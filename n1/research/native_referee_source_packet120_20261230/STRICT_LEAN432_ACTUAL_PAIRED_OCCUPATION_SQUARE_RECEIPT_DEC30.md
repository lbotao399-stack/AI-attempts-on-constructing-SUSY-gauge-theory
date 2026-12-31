# Actual paired-label occupation polynomial square strict Lean 4.32 replay

Source `strict/OriginalActualPairedOccupationSquare432.lean`, SHA256 676d9979a0e98841f4c31023fd0aa7df5c4de43e1fa86bf88459dfc8834b6c2e. Strict stdin exact source replay, lean -t0 -j1 -DwarningAsError=true using original author Paper.Pfaffian and actual original U01 dependencies; EXIT0. Three newly printed declarations (embedded previous proofs not re-counted).

'OriginalActualPairedGram432.pairedOccupation_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualPairedGram432.complexOccupation_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualPairedGram432.actualOccupationSquare' depends on axioms: [propext, Classical.choice, Quot.sound]

The paired polynomial is the actual normalized weighted Gram Pfaffian via the full distinct paired mode subsets. Complex determinant polynomial is the exact labeled Cauchy-Binet sum with the complex-slot factorial, not the pair factorial. Positive real evaluation determines the polynomial, and the actual quaternionic PSD Gram Pfaffian square identity proves the square equality. The old elementary occurrence/positive evaluation/Cauchy-Binet helpers are re-adapted to 4.32; no independent old 4.19 replay claimed. Next extraction of the all-label coefficient with complementary complete subsets and literal selected physical rows.
