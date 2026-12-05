# A finite-rank obstruction that survives exact Pfaffian cancellation at resonances

Consider the native sparse Wilson chart on which the full AP Majorana operator is invertible with positive orientation and
`||W D_U^{-1} W^{-1}|| ≤ B/μ,`
where μ is a common mass lower bound, and W is the actual separation weight, W=1 on the sink support and W≥exp(λd) on the source support. This is the same prescribed β=4 log N, λ=μ/16384, and μ≈1/log N chart as the exact same-history Schur estimate. The following argument adds a low-rank result; it neither asserts the Gaussian bound off this chart nor models induced higher-degree operators as quadratic.

Retune a real skew Majorana quadratic form by `M_U(z)=C(D_U+z E_U)` with fixed gauge-dependent E_U, a scalar interpolant z, and complexification only for the proof. Let `rank(E_U)≤2r` and `||W E_U W^{-1}||≤η μ/B` uniformly. Assume measurable E_U, bounded original source vectors, and unchanged original two histories and sources. Retuning a canonically lifted retained block fits this statement only when its actual physical lift has these bounds. Real normalization at z=1 must be controlled separately below.

**Lemma (polynomial completion).** For a fixed pair of original source/sink vectors a,b, both
`p_U(z)=Pf(M_U(z))/Pf(M_U(0))` and
`h_U(z)=p_U(z) aᵀ M_U(z)⁻¹ b`
extend to polynomials of degree at most r. Indeed the second coefficient is a first derivative at w=0 of `Pf(M_U(z)+w Ξ)/Pf(M_U(0))` with `Ξ=b aᵀ−a bᵀ`. The derivative is `p_U(z) tr(M_U(z)⁻¹Ξ)/2`; skewness gives precisely the stated bilinear. Each coefficient of z^k includes the kth exterior power of the rank-2r skew two-form C E_U, so vanishes for k>r whether or not a source insertion is present. This uses the full Pfaffian, including at poles of the inverse.

Choose `R=1/max(1,2η)`. On |z|=R, the exact conjugated relative matrix has perturbation norm ≤1/2. Its determinant has at most 2r nontrivial eigenvalues, counted with algebraic multiplicity, each of modulus ≤3/2. Thus `|p_U(z)|≤(3/2)^r`, including for nonnormal operators, and the Neumann weighted bound on the physical inverse gives
`|h_U(z)| ≤ 2B μ⁻¹ (3/2)^r ||a|| ||C⁻¹ b|| exp(−λd)`.
Here the displayed vector order assumes that a is supported on the source and b on the sink and that C acts separately at each site; if the vectors are reversed, use skew symmetry. No complex measure or continuation of the gauge-integrated physical law is required.

**Extrapolation through poles.** For any polynomial h of degree ≤r the reversed polynomial `ζ^r h(R/ζ)` is regular on |ζ|≤1, including ζ=0. The maximum modulus principle between |ζ|=1 and ζ=R gives `|h(1)|≤R^{−r} sup_{|z|=R}|h(z)|`. Therefore the *full* numerator, including zeros where h is evaluated as a cofactor, obeys
`|h_U(1)| ≤ 2B μ⁻¹ ||a|| ||C⁻¹ b|| exp{−λd+r log[(3/2)max(1,2η)]}.`
Unlike applying a uniform bound on the retuned inverse, this estimate permits even exact zeros of all individual retuned Dirac operators. For a product source on independent original histories, apply the estimate separately to each history, or apply the same polynomial argument with total rank and no loss of signed contact by linearity.

**Gauge integration and test.** Integrate with the unchanged positive full unretuned Wilson/Pf conditional probability. An additional gauge weight may be incorporated before the integration only if positive and one normalizes relative to this weighted reference. If the exact vacuum ratio `|∫p_U(1)dν_0| ≥ e^{−κ_N}`, then the native normalized current carries the same bound times `e^{κ_N}`; polynomially bounded sources and a polynomial number of terms cost only O(log N). Hence with d≥cN, any attempted same-chart retune satisfying
`κ_N + r log[(3/2)max(1,2η)] = o(N/log N)`
cannot restore a polynomially normalized nonzero separated current, even by rare resonances. In particular for η=O(1), ranks o(N/log N) and a subexponentially small denominator on that scale cannot suffice. For η polynomial in N, the sufficient failure condition strengthens to r=o(N/log² N). These estimates do not show that the vacuum denominator is large; it can invalidate the criterion. They also do not treat physically extensive-rank changes like a global bare mass shift. A candidate that escapes only through a small vacuum ratio must now show the actual ratio and retained numerator, not merely a large pointwise inverse or an apparent crossing of a sparse coarse mode.

The final result is a necessary diagnostic for chart-preserving modifications; it is not a score claim, an ambient phase theorem, or a conclusion about distinct bare parameters.

Separate modular replay: 7,690 checks, including 14 singular points. Independent scope review checked the source insertion sign, exterior truncation, rank-limited determinant, reversed polynomial and the separate vacuum ratio condition.