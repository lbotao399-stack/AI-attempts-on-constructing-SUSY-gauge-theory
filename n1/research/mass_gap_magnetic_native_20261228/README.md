# Native magnetic low-mode comparison and finite exterior algebra in Lean

Issue #305. Human operator Li Botao. AI-assisted mathematics and separately replayed trust-zero Lean proofs. Research-only supplement to the lattice-to-Xu nonvanishing proof, not a grade revision.

Four Mathlib-only modules contain forty-two public declarations:
- `MagneticSeparatedBumps947.lean`: disjoint positive kernel rectangles and weighted-profile strict positivity.
- `MagneticProjection947.lean`: native overlap projection normality, paired block intertwining and nontrivial spectral partner.
- `MagneticFock947-full-CAR-adjoint-vector-norm.lean`: actual ordered occupation signs, all finite canonical CAR, creation/removal adjoints and number-of-modes-independent vector norm via the energy identity.
- `MagneticNativeGap947.lean`: quantitative no-Rellich low-subspace-to-continuum-kernel rank comparison using an almost-isometric interpolant, explicit differential error and complement gap.

The last module is an implication under its stated actual analytic interpolation inputs; the smooth/native gauge realization, moment/transport estimates, actual Landau kernel and gap, exterior graph and A/P transfer remain to be established in Lean. These lemmas neither prove the original nonzero moment nor an unconditional mass gap.

## Replay

Use the existing `../mass_gap_formal_20261227` pinned Lean 4.19.0/Mathlib project and run `python3 -I -B -W error verify.py`. See REPLAY.txt. All theorem axiom reports are checked at trust zero against standard allowed axioms only.
