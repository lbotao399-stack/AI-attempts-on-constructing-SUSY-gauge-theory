# R178 exact replay, proof scope and provenance

D06 Issue #300, evidence PR #303. Wilson–Majorana only; operator
Renko6626; native Astra root and two independent proof/audit lanes.
Input PR `8031da81c4bf9947468958d08c22df756acc2e78`;
initial inspected main `ed62429208e2c7aa478ad453887eff4bdad61bb3`,
latest coordination check `b9c82d1090e4070ee938f74c128929838f6ef85e`.
Frozen criterion `496b64b7c802cf87e13431a8b22630ea45a352a2`.
Actual E14 source blob `c0622959cf28b586e86b71bf18abdea4ca146998`
and R176/R177 original oriented cofactor sources remain unchanged.

- Inside installed Lean 4.36/mathlib project:
  `lake env lean -t0 -DwarningAsError=true /absolute/path/CovariantHodge178.lean`.
  Exit 0, eleven finite algebra declarations, only propext,
  Classical.choice and Quot.sound across the union of printed
  dependencies, no sorryAx/custom axiom.
- `python3 -I -B check_cube_hodge178.py`: 1,920 ordered
  noncommuting cube tests on periodic gauge fixtures and
  27 finite creation/annihilation matrix checks. Exit 0.
- `python3 -I -B verify_force_geometry178.py` (SymPy 1.14):
  1,296 exact Poisson scales, 1,944 truncation bounds, 1,029
  actual SU(2) plane left-force signs, 3,087 Killing/radial row
  identities, 1,029 full-force alignments, one radial Haar
  kernel, 12 scalar normalization, 50 exact covariant-block
  comparison, 36 inverse derivative and 150 rooted derivative
  two-kernel cases. Exit 0. Last four classes are finite periodic
  adjoint-ring tests, not four-dimensional asymptotic numerics.

Exact local scientific bytes:
- `CovariantHodge178.lean`: `23ba11af383c4d2927391f4a6a13fbb58d7525f5`
- `check_cube_hodge178.py`: `b7ed540e8d9b0edc29eae92e09ffa0e6437791c5`
- `e14_covariant_hodge178.md`: `dbbaeb5b34a0886c1524815821411e07c4c88485`
- `one_link_plane_stein178.md`: `d43cca05e1b67145a47538b43ea3708d7124ec4b`
- `verify_force_geometry178.py`: `eeeded655b6d1237330cc7f3e6ee3072e4ab9e63`

No full proof mechanization, field-average simulation, physical
signed angular conclusion, Codex, scoring or new G-register claim.
[R178 independent scope review](independent_review178.md).
The upstream independently reviewed PR #517 intake concerns R177,
not this packet; it replays two Python checkers but not Lean.
