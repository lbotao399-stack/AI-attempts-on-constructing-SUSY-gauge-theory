# XuGap H1 actual-sector interface helpers in Lean

Issue #305. Proof-only standalone helpers for exact PR #1097 candidate a726649c896765f332f6d4f447f0c0ca4ac64dc9. Human operator Li Botao; AI-assisted mathematical derivation and independent cloud replay.

Four Lean modules verify seventeen public declarations:

- `ActualGeneratorCut.lean`: the actual translation generator agrees with the same joint spectral cutoff, and its reduction and fixed-vector identities.
- `FZSeedScaling.lean`: exact source curl scaling including the reversed original curl order, and its interface to the FZ record.
- `HookFixedRadius.lean`: exact compact time-profile interpolation and spatial wall locality from the existing stress law, obtaining a fixed-radius hook translation identity rather than only per-word eventual normalization.
- `HookWardFixedProfile.lean`: a shorter alternate fixed-radius formulation with the actual canonical same-stress profile; this is not additional score credit.

These are the checked helper lemmas, not the full H1 theorem or a proof of the input continuum construction. They retain the actual-sector data supplied by the original written Application and the existing Lean structures. They neither add nor remove scientific axioms from the intended final theorem, nor establish that all those hypotheses hold on the lattice. Do not count H1 or revise either score based on this supplement.

## Replay

Use the exact candidate's existing `../mass_gap_formal_20261227` project at Lean 4.19.0 and pinned Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Build the required imports first:

```sh
cd ../mass_gap_formal_20261227
lake build +XuGap.HookWord +XuGap.FirstDescent +XuGap.FourGenerators
cd ../mass_gap_h1_formal_supplement_20261228
python3 -I -B -W error verify.py
```

The independent trust-zero verifier audits all seventeen public theorem axiom reports. Only standard `propext`, `Classical.choice`, `Quot.sound` are permitted. See REPLAY.txt. No change to the candidate's original `XuGap/*.lean` inventory or evidence list.
