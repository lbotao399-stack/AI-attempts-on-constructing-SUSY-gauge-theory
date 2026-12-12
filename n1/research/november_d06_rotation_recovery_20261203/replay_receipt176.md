# R176 reproducibility and scope receipt

D06 Issue #300 / evidence PR #303. Human operator Renko6626. Native
ChatGPT Astra proof development and two independent AI review lanes.
Input branch head `95064edbd321f109bf836107f42591346560d976`;
live main at scientific start `55730963e6a2ea757c40539c7bab107a992be62b`;
current coordination main `344969d6ff54aed79f6ff278f3328fbfd06dacbc`.
Frozen criterion `496b64b7c802cf87e13431a8b22630ea45a352a2`.
The exact actual source on live main is Eq. (4), Wilson specialization
§9, blob `c0622959cf28b586e86b71bf18abdea4ca146998`.
Original Ward tail integration #512 and scoring #513 are external.

## Commands executed on final mathematical input bytes

- Lean 4.36 with the installed mathlib project:
  `lake env lean -t0 -DwarningAsError=true /absolute/path/SoftClover176.lean`.
  Exit 0, ten finite algebra declarations. `#print axioms` shows only
  propext, Classical.choice and Quot.sound (using subsets); no
  sorryAx and no extra axiom. This does not formalize the continuum
  result, normalizer inequalities as full analytic results, or Haar
  integration.
- Python 3 / SymPy 1.14.0:
  `python3 -I -B verify_soft_clover176.py`. Exit 0, 192 actual
  matrix identities including adjoint thermal seam, 518 assertions
  on independently ordered exact rational noncommuting SU(2)
  faces, 14,190 exact rational shell/differential assertions,
  and 22 symbolic Taylor coefficients. These are exact finite
  fixtures, not simulations of the signed ensemble.

Core local Git blob bytes:

| File | Blob |
| --- | --- |
| SoftClover176.lean | 41d58bc8186cda331b5028dcecb923e521b24ea7 |
| e14_soft_clover176.md | 7c13939826f14586607b1c6417f0a3e523c3de18 |
| sharp_clipping_uv176.md | a52295f277b8d37f842e59d9fc41aa47a681889d |
| verify_soft_clover176.py | 1f867e1ce6df722ed6f7f8c72bf0fce1b01f3a5f |

[Independent AI reviews](independent_review176.md) and [next measured
targets](next176.md). D06 stays partial; no D05/D10 restart, signed
angular continuum or physical sharp denominator closure, or new
score/credit/G entry.
