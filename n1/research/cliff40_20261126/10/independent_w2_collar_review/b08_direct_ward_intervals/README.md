# B08 direct-target measurement and interval propagation, not a launch receipt

The only matched existing target in the proved window is the old m=0
native reevaluation archive, not direct sampling. Its original raw
importance weights have infinite second moment. Do not enter those
descriptive estimates as certified intervals.

## Primary design (no sampler started)
- Original #53 β8 N6 AP operator, exact source sites [0,21,111,126],
  sink t=2, E/B/full rows c,τ,s with their two original C and Cγ0
  projections. Purpose: estimate (D,B) at m=0, -1/82944, -1/41472.
  If a binary64 endpoint would round outside the proved rational mass
  cap, move the deployed native value one unit toward zero and record its
  exact as_integer_ratio. Do not compare a rounded mass as an exact proof.
- Main panel uses direct absolute `|Pf_m|` at EACH declared target m,
  original reversible Wilson prior proposal and native abs-Pf accept,
  original unsaturated literal marks. Preserve rejected repeats and
  randomized direction/parity order. Separate hot/cold independent seeds,
  fixed per-mass pilot budgets, native accepted/rejected records and
  source norms/residuals. No old m-base weights.
- Cap computed literal marks symmetrically at 14,120,000,000 as in
  ../b08_bounded_direct_mark/README.md. For measured intervals that already
  cover finite sampling, between-chain uncertainty, and native numeric
  rounding, inflate each endpoint by 4*10^-484 (absolute clipping and
  signed-to-absolute transfer). The cap is a rigorous bias guarantee, not
  a practical sample-complexity estimate. Markov dependence and nonstationarity
  still need their own certificate; bootstrap/ESS are diagnostics.
- Average the linear channels under each original law before forming
  D=c1τ2−c2τ1 and B=s2τ1−s1τ2. To claim a ratio root require certified opposite
  numerator endpoints, the same fixed parameter law and nonzero D
  uniformly over the WHOLE INTERVAL. Pointwise endpoints do not suffice.
  Signed original raw Ward means are continuous at finite volume with
  strictly positive vacuum Z because their Pfaffian cofactor integrands
  are finite polynomials in bare mass, with bounded Haar integrands.
  Uniqueness, blocking, physical running and volume limit are separate.

## Optional defensive comparison, not a replacement for direct pilots
Let G(U)=sum_i |Pf at m_i| with original fixed Wilson prior, same origins
and actual mass grid. A Wilson-reversible move is corrected by
min(1,G_new/G_old); never resample the current acceptance quantity on
rejection. Ratio a_i=|Pf at m_i|/G lies in [0,1] whenever G>0.
Exact clipped absolute target mean is E_G[a_i F_i]/E_G[a_i].
This shares configurations and removes the old raw weight pole, without
requiring per-mass normalizers. Use logsumexp on native logabs Pf values
and explicit joint zero guards; multiplying a_i by clipped F_i is bounded.
Audit every ratio denominator E_G[a_i] and actual compute (multiple
Pf operations per step). It is not a guarantee of mixing or sufficient
denominator mass. Do not treat matched endpoints as independent.
The three-target finite fixture uses only exact rationals and tests
distinct zeros, same moments, detailed balance, and omission of G ratio.

## Exact interval utility
`python3 -B test_ward_envelope.py` and `python3 -I -B bounded_mixture_check.py`.
The interval reader takes literal rational supplied bounds and requires
the original protocol and direct-target clipped method label. It tests
only algebra/protocol consistency. It cannot authenticate claimed
confidence bounds, infer sample mixing, or launch jobs. Returns no Ward
bracket until an actual whole-interval denominator proof is separately supplied.

The runner also records `sum_signed_clipped` under the direct absolute law.
One may enter certified intervals for their normalized-by-residence means in
`direct_target_absolute_law_sign_weighted_clipped_bounds` mode. In this mode
do NOT divide early by the empirical sign: with q=E_abs sign>0 and
a_O=E_abs[sign·O], signed O equals a_O/q, and both D and B carry exactly the
same q^-2 factor. Thus determinant signs and ratio are unchanged, although
magnitudes must be labeled in this scale. Per-channel clipping error of
a_O is <10^-484 before this division. Mind that the signed and plain modes
are views of one trajectory, not separate independent replicates.

Original archive real timing (not modern hardware): the late 2048
transitions on the eight matched chains span 3.114–4.402 wall seconds
per transition (median 3.493). Mechanically multiplying the proposed 24
chains × 4352 trial steps yields ~90–128 slot-hours, median proxy ~101.
This proxy is neither current ETA nor CPU-core/GPU hours. Old endpoint
reevaluations, actual host configuration and burn behavior differ.
Use a separate authorized qualification first: 8 steps for end-to-end
plumbing, 32 for one native batch boundary, with both hot and cold and
the intended target mass tags. Such short runs are not a production
receipt or statistical result and must not pass the full-run verifier.
Run `archive_slot_proxy.py` with the pinned gzip from the matched archive.
