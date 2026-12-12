# R179 finite verification and source scope

D06 Issue #300 / PR #303. Original Wilson–Majorana only,
Renko6626; native ChatGPT Astra, independent internal reviews.
Parent `3bc0fbff137fcfe8817476c84117c9193e52ffab`, main
`4e13758411b0e111875feb77b2c05c567aabdb09`, frozen
D06 acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`.
The original C/γ5 and signed normalization are unchanged.

- With installed Lean 4.36/mathlib:
  `lake env lean -t0 -DwarningAsError=true /absolute/path/RootedCofactor179.lean`.
  Exit 0, ten finite declarations. #print axioms gives only
  propext, Classical.choice and Quot.sound across the union;
  no sorryAx or custom axiom.
- `python3 -I -B check_rooted_cofactor179.py` (SymPy 1.14.0):
  30 exact quaternionic Hermitian matrices, 60 paired
  Pfaffian/variation, 120 independently differentiated full
  Pfaffian adjugate matrices times a rational filter, 120 complex
  tested traces, 180 even/range, 180 derivative parity,
  176 reciprocal, and 2,112 divided-difference assertions.
  Includes one or several exact zero pairs, equal signed
  eigenvalues, opposite signs, genuine quaternionic off-block
  entries, raw and corrected filter. These are exact finite
  charge-compatible matrix checks, not samples of Wilson fields.
- `python3 -I -B check_lie_bracket179.py`: 1,920 exact
  original ordered noncommuting SU(2) cube splits, 1,920 actual
  mixed-hop splits and one exact nonzero two-link weak-field W₂
  Taylor coefficient. Exit 0, no gauge-integrated extrapolation.

Core scientific bytes:
- `RootedCofactor179.lean`: `5369c1c9853f1e86642b78d1749a44f1b1da0abb`
- `check_rooted_cofactor179.py`: `22db5731fcffe2e3dade7b57c32d30687043b8fb`
- `rooted_oriented_cofactor179.md`: `ff68d3999409b6bfb4e157a0bde7704b08915e52`
- `check_lie_bracket179.py`: `1c689bc4329b2022ffc59c6a2ef028e7ef11edb3`
- `hodge_lie_residual179.md`: `c5ead9d8789d88fecd06c87189f254d36c5c86f3`

No full mechanization, physical signed-state control, score/route
or G-register update, external disclosure or Codex.
[Independent review](independent_review179.md).
