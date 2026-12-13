# R185 replay receipt

D06 Issue #300 / PR #303, Renko6626, original signed AP/P Wilson–Majorana.
Exact parent 20b2d78bf9e0843c18ed8af5b04f44f262546ae2;
observed main 75505b985dff51c164909d695e35051282bc64b1;
frozen D06 496b64b7c802cf87e13431a8b22630ea45a352a2.
Original E14 source c0622959cf28b586e86b71bf18abdea4ca146998,
original finite canonical source 75324f1cb1179284b54652d2eb2dc8f16e2087a5,
#528 ordered interval adjoint d50a387d31d5d97ee7acae78a7f1fea702ab5124,
and prior R179 raw ordered split c5ead9d8789d88fecd06c87189f254d36c5c86f3.
No positive substitution of the signed measure and no new scoring.

- Executed `python3 -I -B r185_packet/check_anchored_cube185.py`
  with exact rational quaternion paths: exit 0, 3,072 exact two
  adjacent ordered defects plus 1,536 unsigned permutation and
  antisymmetrized equivariance assertions; both transported
  endpoints of the exact raw nonzero \(W_{\rm br}\) witness.
  A preliminary replay missed the parity of the input triple
  relative to its sorted order when computing the signed average.
  Corrected that checker sign and reran all cases; no change to
  the analytic definition or fixture.
- Executed `python3 -I -B r185_packet/check_mixed_reflection185.py`,
  exit 0, 14 exact spin/charge/adjoint identities and 2,212 exact
  finite degenerate block, symmetric spectral band, and two-gap
  invertible moment checks. The finite trace reconstructions are
  diagnostics, not simulations of the Wilson measure.
- Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), mathlib,
  actual `lake env lean -t0 -DwarningAsError=true ABS/MixedElasticReflection185.lean`
  from the existing Lake project: corrected an initial unavailable
  transpose notation to an explicit function, final exit 0.
  Seven declarations, no sorryAx and no custom axioms. The two
  order-swaps and redistribution are noncommutative ring identities;
  the finite real antisymmetric mixed trace, paired cut and detector,
  and fixture numerics are algebraic checks. Neither the actual
  path-integral transfer nor moment-uniqueness theorem is mechanized.
- Both separately attributed exact final proof reviews in
  [independent review](independent_review185.md). Main #536
  physical fixed-mass odd threshold/additive signed pressure
  and #537 overlap handoff are distinct, no D06 grade gain.
- Ran `python3 -I -B docs/maintenance/research_index.py` and
  `--check` on the exact branch inventory after adding eight scope
  files plus the scoped README append and generated INDEX.
