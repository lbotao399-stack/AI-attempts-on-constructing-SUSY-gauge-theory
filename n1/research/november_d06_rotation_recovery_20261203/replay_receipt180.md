# R180 exact checks, proof pins and scope

D06 Issue #300 / PR #303, original AP/P Wilson–Majorana.
Human operator Renko6626; native ChatGPT Astra independent
research and proof review. Input
`9cfd37664c204c7290a9b4a4d459a78aa5ca2f60`, main
`27a1f7ceeaf530c5507ea4d5674a9faf37d64b9c`, frozen
D06 `496b64b7c802cf87e13431a8b22630ea45a352a2`.
The original E14 slot and R178/R179 AP/P charge
conventions and exact P at zeros are retained.

- Lean 4.36 / installed mathlib project:
  `lake env lean -t0 -DwarningAsError=true /absolute/path/ConnectedHodge180.lean`,
  exit 0, ten algebra declarations. The union of printed
  dependencies is propext, Classical.choice and Quot.sound;
  no sorryAx or custom axiom. This checks finite algebra, not
  Haar, asymptotic spectral locality, or D06.
- `python3 -I -B verify_connected_hodge180.py` (SymPy 1.14.0):
  120 signed mixed quotient, 120 centered tests, 4 constant
  Laurent double Haar-products, 225 covariant two-link inverse
  derivatives and 225 two-ended bridge bounds on actual small
  adjoint rings, 9 analytic reciprocal derivatives and 9
  separated traces. Exit 0, 712 exact assertions. Small ring
  and signed scalar fixtures are not simulated four-dimensional
  Wilson averages.
- `python3 -I -B check_tested_bracket180.py`:
  exact nonzero −8 weak stencil and 29,458 actual Wilson
  Clifford plaquette words; exit 0. Replayed independently
  by the other math lane on the exact script.

Core scientific Git blobs:
- `ConnectedHodge180.lean` `d8014f81e6e567c62f81d20b07f39b281fe50b73`
- `signed_connected_hodge180.md` `aab9b694c6fa533675a1f2ef81bf4d45e9a4e129`
- `rooted_reciprocal180.md` `13eadbb4cad1bc953093f813da79e0d7cc7fad6b`
- `tested_lie_bracket180.md` `ba10dada42cbd9bb7c9a640849d6b9254357cd44`
- `check_tested_bracket180.py` `02419b9d2327eab4cb9bc3dff0be60838e355cc0`
- `verify_connected_hodge180.py` `70e3051fa759778080107877155ddb40201166a1`

[Separate proof reviews](independent_review180.md). No Codex,
new scope, grading or G-register edit, continuum result or
external sharing. Main intake #527 is only the R179 Lie residual.
