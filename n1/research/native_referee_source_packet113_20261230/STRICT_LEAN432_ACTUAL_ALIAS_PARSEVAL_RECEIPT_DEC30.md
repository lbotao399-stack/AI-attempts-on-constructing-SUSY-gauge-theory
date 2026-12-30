# Actual stationary mixed-radix alias Parseval — exact Lean 4.32 replay

Source SHA-256: 1d46a374396a4336010cb59414ef2ec4c6bd785f82dd145208982ec32c703ed7
Compiler: Lean 4.32.0 commit 8c9756b28d64; Mathlib 81a5d257 pinned author environment.
Command: exact UTF-8 source above piped to lean --stdin -t0 -j1 -DwarningAsError=true, LEAN_PATH pinned Mathlib packages and b1-native432.
Observed session 37390, chunk 05d16f, EXIT 0. Exact captured stdout:
```
'OriginalActualAliasParseval.actualChar_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualAliasParseval.actualChi_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualAliasParseval.actualChar_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualAliasParseval.actualChi_orthog' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualAliasParseval.actualParseval_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualAliasParseval.actualParseval' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualAliasParseval.actualUniformResidueBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualAliasParseval.actualGroupedCoeff_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualAliasParseval.actualGroupedDerivative_Parseval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OriginalActualAliasParseval.actualUniformResidue_convolve' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualAliasParseval.actualDigitResidue_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualAliasParseval.actualGroupedFourier_read' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Actual four-axis residue group Fin 4 → ZMod M, exact complete independent character orthogonality, Fourier Parseval factor M^4, regrouping of a literal finite occurrence coefficient by its residue, exact occurrence Fourier read, and uniform residue probability from one digit at each actual radix (prior native mixed-radix alias bijection) with arbitrary extra probability shifts. Actual derivative envelope D is a named finite occurrence bound, mathematically supplied 18:51:23; no new analyticity or nonlinear history asserted. The literal trigonometric centered-box expression to digital probability is a separate native source. Twelve strict new reports. No grade claim.
