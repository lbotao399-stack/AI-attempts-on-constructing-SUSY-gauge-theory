# R177 reproducibility and scientific scope receipt

D06 Issue #300, evidence PR #303. Operator Renko6626; native ChatGPT
Astra mathematics, exact replay and separate AI reviewers.
Input PR `66962ae526c6059d2af33d6ffc52535c3e95da7e`,
main `b6890d80f0ae15e2ecb77a7dd2d9c30a6d74a8b4`,
frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`.
Checked original E14 input blob `c0622959cf28b586e86b71bf18abdea4ca146998`
and R171/R176 on the same original Wilson stencil.
No Codex, no score, route or G-register change.

- Lean4.36 with mathlib project:
  `lake env lean -t0 -DwarningAsError=true /absolute/path/SharpLocality177.lean`.
  Exit 0, eight algebra declarations, no sorryAx or custom axiom;
  only propext, Classical.choice and Quot.sound in the printed
  union. Includes finite Abel telescoping, exact Jackson mass,
  two-plane rebase, mean/contrast, and shell balance.
- `python3 -I -B verify_sharp_locality177.py` (SymPy 1.14.0):
  72 exact Jackson mass/degree, 2,556 symmetry, 468 squared-kernel,
  540 finite trace-Abel, 120 covariance, 3,320 held-collar product
  ratio, 96 squared density, 96 cutoff-shell widths, and 24 literal
  4D Wilson local trace-shift (nontrivial rational color, spin and
  seam) assertions.
- `python3 -I -B check_midpoint_forces177.py`: 1,152 noncommuting
  force/transport, 100 periodic midpoint, one actual weak Abelian
  force-contrast fixture. Exit 0 and no numerical Ward extrapolation.

Core published bytes:
- `SharpLocality177.lean`: `05a7bcac37a072fde13befae69c0fa1c47f7d9c0`
- `actual_sharp_locality177.md`: `a7333f13a6b9bad5c94638d9477ecc24b3f02bdc`
- `midpoint_and_plane_force177.md`: `19c36d3d9bc5cb81a9aa614a6fafbc61b17da825`
- `verify_sharp_locality177.py`: `c2c91bde65f2b977ae52df6dd50f012281384abf`
- `check_midpoint_forces177.py`: `08f382d98d80118828301465d9f89881da802838`

The Lean replay and finite tests do not machine-prove analytic
Jackson estimates, Haar IBP, or D06. See the [independent
review](independent_review177.md) and [next work](next177.md).
