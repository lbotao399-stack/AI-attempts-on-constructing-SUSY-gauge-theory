# Step16 compact joint Fourier coefficient supplier (third native pass)

Local preparation only, no Codex or GitHub writes. Exact inputs and source
pins are those in joint/README.md and PARTITION-README.md:
main 55e2bc6661418f7c8ba06e46b59394c7bd7e5a5d, owner PR #1639
bf41dc2f4a6efb05ba9ac3c24fa6839f381c732c, Limits blob
6cb1cb6755310124994ad9b99596bf95b2c66336. This specifically addresses
Limits §4 "Joint tests", lines 766–805. The earlier notes' open
integration-by-parts task is now discharged in a unit-coordinate box;
the smooth torus reconstruction and physical input matching remain open.

## What compiles

FourierCoefficients.lean defines an actual complex exponential phase
exp(i ω t), unit-period frequency -2πn, interval integral and product
cube coefficient on Fin d → ℝ with d integer frequencies. It proves:

- IBP directly using the fundamental theorem of calculus; compactly
  supported slices have all endpoint jets zero. Induction gives the
  r-fold IBP formula, with exact sign and inverse complex λ.
- For n != 0, |2πn| ≥ π(1+|n|); at n=0 use the direct integral.
  With M0 and Mr bounds of f and its r-th derivative respectively,
  |c_n| ≤ max(M0,Mr/π^r)/(1+|n|)^r.
- The product cube measure is the product of uniform unit interval
  restrictions. Actual Fubini splitting along any chosen coordinate
  uses measurePreserving_piFinSuccAbove and integral_prod_symm.
  All other exponential factors retain exactly norm one. Choose a
  coordinate attaining max_i |n_i|; the dimension-zero empty list is
  separately scalar and needs no IBP.
- Slice smoothness and derivative bound are derived from genuine global
  ContDiff ℝ r, using the unit affine direction line and multilinear
  derivative operator norm. Compact support **strictly inside the
  coordinatewise open cube** gives endpoint vanishing on neighborhoods
  for every slice; use univ.pi(Ioo ...) rather than the weaker
  pointwise-product-order Ioo. Compact support and global smoothness
  give uniform bounds on the zeroth and r-th derivative and integrability.
- cubeCoeff_bound_compact exposes quantitative constants: M0 is the
  global zero-jet sup bound and Mr the global r-th Fréchet-derivative
  sup bound. For d>0, |c_n| ≤ max(M0,Mr/π^r)/(1+radius n)^r.
  There is no assumed Fourier bound or unknown local-line integral bound.
- summable_weighted_cubeCoeff_compact with r=m+d+2:
  sum_n (1+radius n)^m * |c_n| converges by the checked LatticeWeight
  majorant (1+radius n)^(-d-2). The ordinary complex coefficient
  summability corollary uses m=0. All arithmetic works for zero frequency.
- cubeMeasure_eq_restrict identifies the exact restricted Lebesgue
  product cell used by Mathlib's torus coefficient theorem.

Limits uses d=4p, m=p(D+1+ceil Δ), r=(D+5+ceil Δ)p+2=m+d+2.
Thus the exact exponent budget matches its stated proof. The physical
test Φ is pulled back by the affine coordinate scaling from its larger
box to a unit cube, with strict compact support inside. The conversion
of r-jet norms acquires only fixed box scaling factors. In this
packet the analytic estimates are on that rescaled coordinate space
rather than a formalized arbitrary-length parallelepiped isometry.
The conversion between the physical joint seminorm and the rescaled
M0,Mr is a remaining adapter, not a new physical assumption.

## Precise remaining Fourier identity and cutoff adapter

The pinned Mathlib source supplies the following theorems in
Mathlib.Analysis.Fourier.AddCircleMulti (namespace UnitAddTorus):
- line 49: mFourier n x = ∏ i, fourier (n i) (x i).
- lines 246–253: mFourierCoeff_eq_integral computes the actual coefficient
  over {x | ∀ i, x i ∈ Ioc (a i) (a i+1)}. Our cubeMeasure_eq_restrict
  matches that domain and normalized product measure exactly.
- Mathlib.Analysis.Fourier.AddCircle lines 132–139: fourier_coe_apply
  gives exp(2π i n x/T) on real representatives.
  Setting T=1, n→-n and taking the product identifies mFourier (-n)
  with cubePhase on the cell, including the correct phase sign.
- lines 319 and 328: hasSum_mFourier_series_of_summable and
  hasSum_mFourier_series_apply_of_summable give norm convergence
  in continuous maps and actual pointwise HasSum respectively when
  the coefficient family is Summable.

Consequently the exact next implementation is:
1. Periodize the smooth compact interior function to a continuous
   function on UnitAddTorus( Fin d ); because the function vanishes
   on a neighborhood of every boundary face, adjacent cells agree
   smoothly. Prove equality on the chosen cell. This quotient
   construction is **not** implemented in this packet.
2. Identify its mFourierCoeff with cubeCoeff by the cell and complex
   exponential identities above (for complex coefficients smul=mul).
   Use the proved Summable with the theorem at line 328, not an
   assumed series equality.
3. In original coordinates pick smooth single-position cutoffs
   supported inside the larger box and equal to one on the original
   box. Multiply the positive-frequency mFourier monomials by the
   product of these cutoffs. Within the larger box pointwise HasSum
   gives the test times the cutoffs, equal to the actual compact
   test; outside the cutoff support every term vanishes. The
   positive-frequency character factors by physical position after
   flattening the four coordinates of each. Verify derivative norms
   ≤ fixed constant times (1+radius)^m by Leibniz and each
   derivative of exp(2π i n t). This product-cutoff profile
   derivative and reconstruction adapter is not formally completed.
4. Plug cubeCoeff_bound_compact and the actual pointwise HasSum into
   LatticeWeight.finiteEval_fourier_bound, with the exact physical
   profile estimate from Limits(8) (or (1) at fixed retained period).
   The coefficient/sum side is no longer an independent assumed
   decay estimate.

AddCircleMulti.olean and AddCircle.olean were absent on the pinned
local build. No dependency-heavy build was started because the root
was concurrently building the actual owner chain. Exact import
target for steps 1–2 is Mathlib.Analysis.Fourier.AddCircleMulti;
verify and compile these missing steps rather than labeling this file
as proof of pointwise reconstruction or derivative series convergence.

Step16 still requires contact-completed coefficients/functionals
matching the actual Products prescription and selected cutoff-then-
volume limit, not an arbitrary extension of TimeOrdered tests.
Partition.lean supplies the actual smooth joint partition and global
extension after obtaining the true compact limit and uniform local
jet bound. No end-to-end Step16, regulator bound, or main theorem is
claimed.

## Replay and lock

Lean 4.32.0; Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
From issue1655-review/flat-assembled, with existing LatticeWeight.olean:

    export PATH=$LEAN_432_BIN:$PATH
    set -o pipefail
    lake env bash -c 'cd ../step16-prep/joint; export LEAN_PATH="$PWD:$LEAN_PATH"; lean FourierCoefficients.lean' | tee ../step16-prep/joint/fouriercoeff.log

Observed EXIT0, 514 source lines, 29 printed axiom audits, all
exactly propext, Classical.choice, Quot.sound; zero compiler warnings,
no sorry/new axiom. FourierCoefficients.lean SHA256:
3fc94e974af75fa1a15f10917356e2e3ec08d13d0c7279a114b0e891beb556a6.
fouriercoeff.log SHA256:
00bf1dda872472cd3f601cbbf00e7ce7a9817ac7187ade391842beeaf46d6d51.
LatticeWeight.lean and Partition.lean remain unchanged.
