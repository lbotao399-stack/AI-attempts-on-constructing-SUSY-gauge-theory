# XuGap H1 shared finite-part and rooted-gradient interfaces in Lean

Issue #305. Narrow proof-only supplement to the exact #1097 candidate a726649c896765f332f6d4f447f0c0ca4ac64dc9. Human operator Li Botao; AI-assisted mathematical derivation and independent trust-zero replay.

Seven modules check twenty public theorem/constructor declarations. The B6 pieces construct the shared Wilson/angular coefficient list and common remainder, derive the linear UnitGradient record and actual reference mean primitive, and establish termwise finite-tensor rotation, parity, locality and admissibility. The rooted-gradient path then reaches the strict real tensor vacuum estimate from one actual Descent-style rooted displacement identity, bypassing unnecessary CircleData wrappers with explicit rooted curl/tensor/cone lemmas.

All scientific hypotheses remain visible: actual original common coefficients and finite-part estimates, physical seed/primitive exactness, same-sector spectral and spin data, actual displacement identity and estimates. These are checked interface lemmas, not verification of every such hypothesis on the lattice, not the final H1 composition, and not an unconditional mass gap. No assessment change.

## Replay

Use the exact candidate project `../mass_gap_formal_20261227`, Lean 4.19.0 and pinned Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Build the original dependencies:

```sh
cd ../mass_gap_formal_20261227
lake build +XuGap.AngularTests +XuGap.WilsonWord +XuGap.UnitSeparation +XuGap.AngularMotion +XuGap.CircleMotion +XuGap.CurlBound +XuGap.HookShell +XuGap.ConeStrict
cd ../mass_gap_h1_rooted_supplement_20261228
python3 -I -B -W error verify.py
```

The verifier creates an isolated temporary overlay of the already built exact candidate's original .olean files, then elaborates the new modules in dependency order at trust zero. It never changes the original source inventory or evidence file. All twenty public declaration reports are audited for allowed standard axioms. See REPLAY.txt.
