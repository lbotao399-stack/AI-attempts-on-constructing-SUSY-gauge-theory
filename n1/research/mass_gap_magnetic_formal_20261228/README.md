# Magnetic reference algebra and separated pair positivity in Lean

Issue #305, adjoint overlap lattice-to-Xu gap. Human operator Li Botao; AI-assisted derivation by OpenAI Codex/Dot, with separate mathematical review. This proof-only packet is independent of the conditional XuGap score.

The five standalone Lean 4.19 modules import only pinned Mathlib and formalize twenty-one declarations:

- `MagneticPairAlgebra947.lean`: four-dimensional real Cauchy–Schwarz by six squares, positivity of the mixed determinant of two quaternionic Gram matrices, and the algebraic normalized total.
- `MagneticCocycle947.lean`: fixed integer quaternion generators, central seam cocycle, parity cocycle and exact gauge-frame consistency.
- `MagneticPositiveProfiles947.lean`: dense complement of a point, positive off-diagonal selection from continuous nonnegative data with positive integral, and the concrete unit four-torus.
- `MagneticPairIntegral947.lean`: exact iterated mixed determinant integral from six integrable normalized coordinate functions.
- `MagneticGram947.lean`: antiunitary paired Gram orthogonality, equal norms, two-slot Bessel inequality and quaternionic coordinate signs.

These lemmas are ingredients in the explicit magnetic reference and positive saturated two-bilinear pairing of #1075. They do not themselves construct a smooth magnetic connection or native lattice zero modes, prove the actual frame-to-coordinate Gram normalization or original A/P transfer, or establish the original physical nonzero moment. They do not change any assessment or assert an unconditional mass gap. The mathematical dependency audit and geometry are in the separate proof-only archive.

## Replay

Use the existing `../mass_gap_formal_20261227` Lean project, its Lean 4.19.0 toolchain and all exact manifest revisions (Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b). Once its dependencies/cache are present:

```sh
python3 -I -B -W error verify.py
```

The verifier runs every module at trust zero, treats warnings/unexpected output as failures, and checks the explicit axiom reports of all twenty-one public theorems against only `propext`, `Classical.choice`, and `Quot.sound`. No unapproved axioms or admitted proofs. Independent cloud replay on the pinned toolchain is recorded in `REPLAY.txt`.
