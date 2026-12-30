# Independent technical review: compact joint Fourier coefficients

## Locked inputs and review scope

Native independent same-family review; no Codex, GitHub action, source change, or dependency build. Reviewed the complete 514-line `FourierCoefficients.lean`, its imported `LatticeWeight.lean` radius/weight/counting argument, the original Limits §§1,4–5, and the relevant pinned Mathlib Fourier API source. Compiler replay is being performed independently by the parent; this report does not count inspecting the author's log as an independent replay.

- Reviewed source SHA256: `3fc94e974af75fa1a15f10917356e2e3ec08d13d0c7279a114b0e891beb556a6`.
- Main commit: `55e2bc6661418f7c8ba06e46b59394c7bd7e5a5d`.
- `overlap_schedule_limits_dec26.md` blob independently verified: `6cb1cb6755310124994ad9b99596bf95b2c66336`.
- Mathlib: `81a5d257c8e410db227a6665ed08f64fea08e997`.
- Author log SHA256 verified: `00bf1dda872472cd3f601cbbf00e7ce7a9817ac7187ade391842beeaf46d6d51`; 29 printed audits, each the three standard axioms. No `sorry`, `admit`, new axiom, unsafe, or native_decide occurs in the reviewed source.

## Verdict

**SCOPED PASS, contingent on the parent's independent compiler replay.** No mathematical defect found in the unit-coordinate-cube coefficient estimate or its polynomially weighted absolute-summability conclusion. This discharges a real analytic supplier in Limits §4, not the complete Fourier reconstruction, physical compact-test extension, or Step16.

## Checks

1. **Normalization and phase sign.** `unitIntervalMeasure a` is Lebesgue restricted to `(a,a+1]`, mass exactly one. Its finite product is a probability measure, and `cubeMeasure_eq_restrict` identifies it with the corresponding restricted product Lebesgue measure. Thus there is no missing unit-cell-volume factor. `cubePhase` is the product of `exp(-2π i n_j x_j)`, the correct coefficient sign for a reconstruction by positive-frequency characters. The sign agrees with Mathlib's `mFourierCoeff = integral (mFourier (-n) • f)` and `fourier_coe_apply` at period one. The exact phase/coefficient identification with the torus API has not yet been formalized.

2. **IBP and endpoint jets.** Differentiating the phase gives λ=iω. FTC gives `I(g)+λ I(f)=0`, so `I(f)=(-λ)^(-1) I(g)` as coded. Iteration requires only C^r, with continuous r-th derivative and differentiability of each lower derivative. Vanishing on neighborhoods of both endpoints annihilates every endpoint jet. This is stronger and safer than assuming only f itself vanishes at the endpoints. The final compact theorem discharges it from `tsupport f` contained in the coordinatewise open product cube; the product-set condition is the right one, not a vector-order interval. Composition with each continuous coordinate insertion proves the required eventual zero for every transverse slice.

3. **Fubini.** `cubeCoeff_split` invokes the measure-preserving finite-coordinate splitting and `integral_prod_symm` with an explicit Integrable hypothesis. The final compact theorem obtains this from continuous phase times continuous compactly supported f; it does not silently exchange arbitrary improper or merely conditionally convergent integrals. The transverse phase remains norm one. The transverse measure's mass one accounts for the absence of an extra volume factor.

4. **Uniform coordinate derivatives.** The coordinate line has unit direction in the actual finite-product sup norm. Its r-th directional derivative is evaluated by `iteratedFDeriv`, and the multilinear operator-norm bound gives slice derivative norm no larger than the global r-jet norm. The proof uses actual global C^r and compact support; support of the iterated derivative is compact. Bounds are therefore uniform in the transverse coordinate rather than newly chosen per slice. `cubeCoeff_bound_compact` exposes the quantitative zeroth/r-th jet bounds, so the result is not only nonquantitative existence of a test-dependent summability constant.

5. **Max frequency and zero frequency.** For positive dimension, a coordinate attaining `radius n = max_j |n_j|` is chosen by a finite supremum. For a nonzero chosen integer frequency, `2|n_j| >= 1+|n_j|` gives the stated π factor. At zero, the direct integral is used, not division by zero. Consequently the single uniform constant is `max M0 (Mr/π^r)`. The algebra also permits r=0. The coefficient-bound/summability wrapper is explicitly for dimension d+1, so it does not prove the empty-dimensional case; Limits assumes p>=1 and has dimension 4p, so that omission does not obstruct this application. A scalar empty-list lemma should be stated separately if an all-list API needs it.

6. **Exact exponent budget.** Let physical joint dimension q=4p and m=p(D+1+ceil Δ). The source's r=(D+5+ceil Δ)p+2 is exactly m+q+2. The Lean theorem uses `m+(d+1)+2` for actual dimension d+1; there is no off-by-one. Multiplication by `(1+radius)^m` leaves precisely `(1+radius)^(-q-2)`. `LatticeWeight` counts integer sup-norm boxes `(2r+1)^q` and majorizes each radius shell by the whole box, yielding a convergent inverse-square radial majorant and finite bound `2*2^q`. This intentionally wastes one shell power but is valid. Ordinary complex coefficient summability follows from the m=0 absolute bound.

## Explicit remaining adapters and nonclaims

- **No Fourier HasSum or reconstruction is proved in this file.** Summability of the actual coefficient numbers alone does not identify their sum with f. One still needs the continuous periodic quotient lift, equality with f on the chosen cell, and exact torus coefficient identification before applying Mathlib's uniform/pointwise Fourier theorem.
- **No derivative-topology Fourier convergence is proved.** To pass derivative contacts one needs reconstruction/convergence at the required derivative level (or an appropriate Schwartz/jet topology), not just pointwise HasSum or an interchange with finite point evaluations. Weighted coefficient summability is useful input but is not itself that theorem.
- **Product cutoffs and physical coordinates remain adapters.** The positive-frequency character must be grouped into p physical positions, multiplied by smooth cutoffs, reconstructed as the original compact test, and shown to satisfy the product-profile growth estimate. Arbitrary physical box lengths require the affine pullback with derivative scale factors and normalized coefficient Jacobian bookkeeping. The unit-cell theorem is correct; it should not be described as an already formalized arbitrary-box theorem.
- **The source C^r seminorm is coordinate partial derivatives, whereas the theorem exposes a Fréchet operator norm.** In finite fixed dimension these are controlled with dimension/order-dependent constants, but that norm-comparison/physical rescaling adapter is not proved here. This is not a new analytic obstruction or a dimension-uniform claim.
- **Uniform translated-box estimates require uniform physical inputs.** The coefficient theorem has no dependence on a except its cell, but compactness-derived constants for an arbitrary family of f's are not automatically uniform. Limits §5 still needs its uniform translated-box physical bound and partition argument.
- **Actual physics remains open at this interface.** This file does not identify the contact-completed Products functional with the actual Target coefficients; establish its joint profile bound; select a common cutoff/volume subsequence; or justify a uniform finite-volume all-Schwartz bound. Preserve source order: cutoff limit, then volume limit for compact tests, then global Schwartz extension. No mainline completion score follows from these helper theorems.

The accompanying `FOURIER-README.md` accurately distinguishes the coefficient result from these gaps. A safe handoff description is: “unit-box integration-by-parts coefficient decay and weighted absolute summability formalized; reconstruction, physical profile/contact fit, and limit adapters remain.”
