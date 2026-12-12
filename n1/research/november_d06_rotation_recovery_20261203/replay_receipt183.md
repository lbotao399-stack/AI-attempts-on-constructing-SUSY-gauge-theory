# R183 replay receipt

D06 Issue #300 / PR #303, original AP/P Wilson–Majorana, Renko6626.
Parent 3ab72e1874db02ccf968e322aa830ee76d2f4dc8, main
9cc248044e78044d4f25d7c2b365d0b67b80a875, frozen D06
496b64b7c802cf87e13431a8b22630ea45a352a2. #528 two-interval blob
d50a387d31d5d97ee7acae78a7f1fea702ab5124, R182 main derivation
afb80615e3068bd4ae724567c36aab37df259349, original E14 waveform
and Wilson hop c0622959cf28b586e86b71bf18abdea4ca146998.
No regulator, owner, route or credit change.

Actually run on cloud with Python 3, exact rational arithmetic:
- `python3 -I -B check_high_band183.py`, exit 0: 1,024 exact
  directed trace reconstructions; 5,360 inclusive spectral layer
  identities; 16,080 window/reflected-square inequalities. These
  include repeated energy eigenvalues and the cutoff atom.
- `python3 -I -B check_temporal_row183.py`, exit 0: 51 exact
  rational-link Taylor jets for periods 6, 9 and 36, full
  spacetime N=6 fixture, and 564 exact transported Leibniz and
  periodic adjunction assertions. Ordered path and fully transported
  R179 split were evaluated in quaternion polynomials modulo t^4.
  Actual output force on the mu link was retained. No numerical
  Wilson ensemble simulation was run.
- With Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
  and existing mathlib, `lake env lean -t0 -DwarningAsError=true ABS/ProjectedTemporalBand183.lean`
  from its Lake project, exit 0. First import lacked distribution
  of multiplication over the finite sum; added the existing
  GeomSum import and reran. Eight declarations: product/profile,
  anchored threshold and division, finite layer and inclusive
  atom, true force algebra and cubic value. Only propext,
  Classical.choice and Quot.sound in axiom prints; no sorryAx
  or custom axioms. This does not verify the continuum or limit.
- `python3 -I -B docs/maintenance/research_index.py` and
  the same command with `--check` on the exact branch file
  inventory including eight new scoped files, passed.
- Two independent native reviewer exact hashes recorded in
  [review](independent_review183.md).

Neither finite checker selects the physical \(\lambda\) or controls
the discarded signed pair. Main #533 unrelated overlap extension.
