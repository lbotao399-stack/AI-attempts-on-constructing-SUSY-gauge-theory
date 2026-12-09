# Independent audit: D06 action-score projection and original singular count (R93)

Wilson–Majorana D06, Issue #300 / PR #303, base commit
`761f6f87a74ded415d480d4c0870606ce7372f6e`.
Human operator Renko6626. Native Astra mathematical referee r93_referee,
independent of the note authors; no Codex. Verdict: **accept all four as
restricted analytic results on the stated strict-strip calendar**. This
is not a proof of physical H3 or a reconstruction of a tuned continuum
SYM trajectory. Frozen Git blob identifiers (independent of final paths):

|Reviewed object|Git blob|
|---|---|
|actual_action_score_gap.md|89cdafc80345be75b1e5966966580494d0f60562|
|actual_action_score_projection.md, including (14)–(15)|f1fc03c62838a9a1bc052727acfc0063f7b51858|
|actual_rectangle_scalar_comparison.md|97e38095f5fa689a67004e551421ca3c2316e42f|
|actual_localized_singular_count.md|5dd4b890586ef7ab12490d453d8ca84d82b9bcb2|

## Checks against actual inputs

Read original site-cut coherent transfer, owner commit
`dca73e7869c364b5a1a712f1da1ce65a6974ef6a`, blob
`75324f1cb1179284b54652d2eb2dc8f16e2087a5` §5 (19)–(23),
and four-axis all-AP continuation at
`548321c0d44bf166c895ad11d69bf25978425a54`, blob
`be98d82487246de323997d672db2f502a037ea08` (the cut).
Checked R78 finite-read law/TV `69cec95f49d52927e6a12e564e7cd27e2de68d43`,
R84 singleton moments `cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9`,
R92 correlated drift/jet floor `9d077dea4289be49fcca78e4c6698649c8f50e8a`
(9)–(14), R92 original gate and pressure endpoint/rank conclusions
`55194eedbca562472f73a3b4018121023c26d23e`, and R92 fieldwise
magnetic kinetic bound (3) `31304e5e7e779bdabe0a9babdd3c18642a537c34`.
These are project inputs; this review did not reprove every predecessor.

* **Six scores.** Distinct outgoing links at a plaquette corner share
  exactly one unoriented elementary face (large N). Differentiating
  the two independent factors gives the signed mixed deficit entry
  −c_p/4, not a color-summed derivative. Keeping just the three
  diagonal-color pairs in the Hessian square gives 3/16 per plane;
  real and imaginary Fourier weights add, then divide by V. The
  frozen-geodesic commutator remainder costs at most
  C sqrt(I_p) times the sum of the four tangent squares. Cauchy and
  the fourth gradient moment pay O(V/sqrt(beta)) after multiplying
  by beta, including negative-trace plaquettes. In the R92 native
  jet formula the rank estimate gives spatial/ensemble L1 and L2
  for the inverse-square endpoint density of orders log beta and beta.
  Its L^(4/3) norm paired with the L4 gradient-square (order beta^-1)
  is o(1). This is a correlated expectation with the actual tangent;
  neither independence nor a uniform positive Hessian is invoked.
  Use the compressed polynomial jet on the negligible bad set. The
  resulting uniform six-matrix lower bound is for the static
  covariance at every k; the averaged scalar can still have zeros.

* **Projection.** Haar IBP gives compact support to the required score
  cross kernels, not to general mark covariances. Checked joint
  Schur bound, noncommuting order B p(G) B*, doubled polynomial,
  PSD monotone addback, and the G=0 scalar branch. For scalar complete
  projection, small momenta use geometric convergence, high momenta
  use the smooth sampled test with its Fourier aliases; the arbitrary
  normalization-volume loss is paid only on the stated calendar. For
  all six orientations the order-four guard jets and the all-k Gram
  instead give the pointwise short-range bound: take J proportional
  to d/R below the support threshold, then invert with 1/V and use
  Cauchy across modes. No factor V survives. For an active plaquette,
  pairing L I_p with an arbitrary smooth exterior test annihilates
  the integrated gradient overlap; density gives zero exterior
  conditional expectation under the genuine compressed law even if
  its drift reads exterior links. The finite J approximant has this
  cancellation term by term; its L2 distance to the projected mark
  contracts under conditioning. This pays the *projected* exterior
  component; it does not bound the size of the residual itself.

* **Original width-one rectangle.** The cited physical-source formula
  (23) alone cannot justify a colored insertion. Instead fix temporal
  gauge with a remaining temporal bond outside the strip (j<N).
  Both rails are identity; the contraction of the two short bonds is
  the sum of products of real adjoint entries. Their multiplication
  commutes with the slice weights; the Haar holonomy averages only at
  the seam to P. T=M_g K M_g is positive trace class before imposing
  Gauss' law and commutes with P. Thus the exterior eigenvector is
  neutral, while the interior sum is unrestricted. The spectral
  second difference is nonnegative without any norm comparison
  between sectors. Sum of squared entries =3 restores W(0)=1.
  The first difference gives W(j)>=1-j(1-W(1)) all j<N using only
  second differences for j+1<N. This uses original all-AP time
  closure; R78 TV is applied subsequently to bounded loop traces.

* **Root, gap, and trace.** A nearest step crossed through three
  whole coordinate runs gives at most three conjugated strips, not
  O(d) such strips. For cut edges use a uniform dimensional matrix
  norm bound. The L6 interpolation uses weights 2/7,5/7 against
  L2,L30, leaving d^(6/7). Free annular summation by parts on the
  shifted AP mesh at scales >=|m| gives (1+d)^-3, enough for every
  fixed subquadratic weighted squared column. In the scalar Born trace
  the gamma5 acts only on spin and the free column is color-scalar;
  tr_Ad(U-I)=-||U-I||_HS²/2, while the operator norm of the same
  linear term need not share the gain. The exact quadratic part has
  two factors of the rooted mismatch on the same history; all
  estimates use gated true singular projectors. Translation is used
  on invariant site diagonals only. No unprotected inverse on a bad
  field is integrated against a TV error.

* **Translated localization and bootstrap.** Normalize windows by the
  translate sum of squares; their discrete gradient-square sums cost
  O(1/L²). Each rooted unitary conjugates the *same* original projector
  but need not commute with the free projector. The essential bound
  per center is tr(F chi_j P_j chi_j F)<=tr(F chi_j² F); cyclic
  trace and the window partition return tr F, not the number of
  centers times tr F. Free Wilson low modes at threshold t are within
  a ball O(t) of k=0 (other corners have Wilson mass of order one),
  hence tr F<=CVt⁴. Sup norm of finite hops and bounded incidence
  handle the actual commutator. The correlated link-error square in
  L³ pairs with the site density in L^(3/2). Rumin's count applies
  before its crude rank upper bound: on the spectral gate,
  tr(WP)<= (s+|m|)tr P; N^-2 is absorbed for s>=c/beta. Stationarity
  gives ||rho||_(3/2)<=C(s r(s))^(2/3). Outside the gate P=0.
  Choose Lt sufficiently large then s/t small to absorb the two linear
  errors. Young on A s^(2/3)r^(2/3) gives a fraction of r plus
  O(A³s²). This improves an expected normalized rank, not the rank
  of every configuration.

* **Exponents and scope.** Splitting the extended free column at
  distance s^-1/2 pays an L³ HS norm O(s^1/2): near cost O(Rs)
  from gauge-invariant site evaluations, far O(1/R) deterministically.
  Breaking dyads at t² pays respectively t²+A³S and t²+A²S in
  L1 and L^(3/2), plus S² and beta^-1/S. Balances are (t,S)
  exponents (14/53,25/53) and (21/80,19/40), giving 28/53 and 21/40.
  L² interpolation has limiting low-norm weight 1/2, approached but
  not reached, hence a variance exponent 41/40 minus arbitrary
  fixed epsilon, not the endpoint. Multiplying the variance bound
  by the mass-averaged/common-selected Fourier ceiling beta^(25/53)
  gives squared-covariance-sum exponent 1173/2120 minus epsilon;
  center at each mass before averaging. The near radial window grows
  only logarithmically relative to the a^-1/2 scale. The source
  itself has not been shown small after physical normalization at
  fixed nonzero separation. No tuned-mass, charged-sector gap,
  rotation closure, global route obstruction, or change of score.

## Independent finite checks

In the pinned Lean 4.36.0 project environment, ran
`lake env lean -t0 -DwarningAsError=true ActionScoreAlgebra.lean`
against the actual artifact (blob `21fd21bf6ab59c8dd5b5fbdb68ee44cdc989afe2`):
exit 0, eleven axiom prints, no sorryAx (only standard
propext/Classical.choice/Quot.sound where used, projected-column
identity axiom-free). Separately reran
`python3 -I -B verify_action_score.py`, blob
`7da8c67c3a558f44b6ed803d8330c941788ee32c`: exit 0,
plaquettes, score, transfer, born, conditional_score, bands all ok.
The finite discrete conditional-score example checks only its
algebraic analogue; the actual proof uses conditional Haar IBP.
These finite/Lean checks cover algebra and selected arithmetic,
not the full analytic inequalities, which were reviewed separately above.
