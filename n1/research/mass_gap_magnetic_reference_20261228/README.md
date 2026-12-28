# Magnetic reference spin and rectangular Schur algebra in Lean

Issue #305, adjoint overlap lattice-to-Xu gap. Human operator Li Botao; AI-assisted derivation and independent cloud replay. Separate proof-only supplement to the conditional XuGap rubric.

Three Mathlib-only modules verify sixteen public declarations: explicit Euclidean gamma and chirality algebra with the real spin antiunitary; injectivity of a nonzero intertwiner from a two-dimensional quaternionic line and the finite cokernel dimension; rectangular block Schur equations and stability of injectivity under a quadratic bounded correction.

These are finite ingredients in the explicit magnetic Landau–Schur reference construction used to simplify the written #1075 nonvanishing argument. They do not establish the actual smooth Landau kernels, analytic closed-range inverse and uniform perturbation bounds, native overlap interpolation, actual A/P transfer, original physical `ξ`, or the unconditional Lean mass-gap theorem. No score change.

## Replay

Use the existing `../mass_gap_formal_20261227` project with Lean 4.19.0 and the pinned Mathlib manifest (c44e0c8ee63ca166450922a373c7409c5d26b00b). Run:

```sh
python3 -I -B -W error verify.py
```

Each module is elaborated at trust zero. The verifier checks each public theorem's explicit axiom report and permits only standard `propext`, `Classical.choice`, `Quot.sound`. See `REPLAY.txt` for the actual independent result.
