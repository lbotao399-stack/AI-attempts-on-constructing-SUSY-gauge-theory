# Independent R165 audit: the full one-link additive subspace

D06 Issue #300 / PR #303; operator Renko6626, native Dot
additive_review165, original Wilson–Majorana only. Parent commit
a7fdc36992c1fecc66373aba8f17b01ee90f36a5. I checked the source
assumptions against R134 clip_entropy134.md
910b34a068585baa255d1135b4571d86ac7204f4, R154 mask_gap154.md
199289fca28db4431575d9f1cfdf02c29449ab5c, R162 shared_tree_masks162.md
f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0, R163 one_link_jets163.md
a65631730c0fe801cf40fe9d367464f24b5775e3 and R164 shape_frame164.md
c1ab6798924a1495b14b5224a65e9863b5dba4bc. This is an independent
internal AI mathematical audit, not human or Lean formalization of the
analytic estimates.

**Verdict:** the extensive near-isometry of the additive space for any partition into disjoint blocks, its
orthogonal mass-score fit, and the stated single-coordinate degeneracy of
the within-mask residual follow. The actual terminal source coupling
invoice or long signed angular contrast is not supplied by this result.

1. On a strong fixed Wilson mask exterior, write the compact fiber
   potential as `V=Σ_i v_i−F_*`. This uses the actual R154
   no-shared-plaquette hypothesis; the force bounds originate in R134
   and are preserved in `μ_*` by R163. Each single-link partial
   derivative is uniformly bounded and the simultaneous Hessian
   has signed quadratic-form/operator bound `H=O((1+logβ)^2)`. The
   whole actual conditional Poincaré gap is `cβ`; no full-volume
   unconstrained gauge gap or curvature sign is used.
2. The true marginal has potential `V_i=v_i−h_i`, where `h_i`
   is the log integral over all other free links against their fixed
   vMF factors. Uniform original one-link force bounds the oscillation
   of this integral's logarithm by a constant independent of all
   other variables and their number. Thus the marginal vMF comparison
   gives gap `cβ`. Differentiating the positive normalized integral
   gives `∇h_i=E[∇_iF_*|U_i]` and
   `Hess h_i=E[Hess_ii F_*|U_i]+Cov(∇_iF_*|U_i)`. No comparison
   to independent Wilson link kernels is substituted in either
   derivative. The second term has operator norm bounded independently
   of the number of links, by the single-link force bound.
3. For smooth centered `f_i`, set `X_i=−∇L_i^(-1)f_i` using the
   true marginal diffusion convention `L_i=−div_{μ_i}∇`.
   Then `div_{μ_i}X_i=f_i`. The spectral gap gives
   `E|X_i|²≤Cβ^-1 E|f_i|²`, and marginal Bochner applied to this
   gradient gives `E|∇X_i|²≤C E|f_i|²` because the absolute
   marginal Hessian bound is `Cβ` and sphere Ricci is bounded.
   Smooth solutions exist on each compact smooth positive-density
   fiber; smooth centered functions are dense in the marginal L².
   There is no appeal to a gap on arbitrary one-forms.
4. Put `g_i=∇V_i−∇_iV=∇_iF_*−∇h_i`,
   `X=(X_i)`, and `R=Σ_i⟨g_i,X_i⟩`. Then `E R=0` because
   every `g_i` is conditionally centered at its own link. The
   simultaneous norm of `∇g` is bounded by `O(H+1)` by the
   signed joint Hessian plus an operator direct sum of marginal
   derivatives, with no absolute row sum. In the `(∇X)^*g`
   term it is essential that `∇X` is block diagonal: its squared
   norm is bounded by `CΣ_i |∇X_i|²` using the individual force
   bound, not a bound on the full extensive vector `g`.
   The actual fiber gap then proves
   `E|R|²≤C(β^-1+H²/β²) Σ_i E|f_i|²`.
5. For the product test vector field, the weighted divergence
   identity has `tr((∇X)^2)`, not automatically a squared norm
   for arbitrary vector fields. Here both it and Ricci split into
   their individual-coordinate terms, since `X_i` depends only
   on `U_i`. Therefore the joint and summed marginal identities
   differ exactly by
   `Δ=E[<X,(Hess V−diag_i Hess V_i)X>]`.
   The Wilson diagonal bulk Hessians cancel here; consequently the
   difference costs `CHβ^-1 Σ_i E|f_i|²`. Also
   `div_μ X=F+R` for `F=Σ_i f_i`, and joint integration by parts
   followed by the actual marginal integration by parts gives
   `<F,div_μ X>=Σ_i E|f_i|²=:S`.
   Thus `||F||²=2S+||R||²−||div_μ X||²=S+||R||²−Δ`,
   which avoids paying the square root of the error in `R`.
   The relative error is `O((1+logβ)^2/β)` for all large β.
   This extends by density to all marginal L² functions, and
   real and imaginary parts handle complex Fourier coefficients.
6. The addition map `T` from the direct sum of centered actual
   marginal L² spaces consequently has `G=T* T=I+O(H/β)` in
   operator norm. It has closed range and the exact additive fit
   is `TG^-1 T*`. Measurability across exteriors follows
   directly from actual conditional expectation operators and the
   uniformly convergent Neumann series for `G^-1`; alternatively
   work in the direct integrals of the centered spaces. Applied to
   `q−P_S q`, its complement is orthogonal to every centered
   one-link function, hence has zero conditional expectation
   with respect to `(Y,U_i)) on the strong exterior. This is
   stated for the within-fiber residual; adding back `P_S q`
   retains an arbitrary exterior mean. The zero extension of the
   fit across weak exteriors has exact `P_S` projection zero
   and does not impose degeneracy there.
7. Under a fixed physical gauge transformation every edited
   compact link transforms by its own left/right isometry, and the
   exterior is sent equivariantly. The full additive space and
   strong predicate are intrinsic under these maps. Unlike the
   fixed-axis subspace in R164, no choice of root axis is used;
   root-conjugation average is harmless if desired. In the
   common chart a fixed exterior determines the gauge map, so
   it is still a product-coordinate isometry. Contraction of
   the actual orthogonal fit and the R162 tower/average form
   control give the R164-style energy price for the subtraction.
   This is a paid modification of the actual unmarked heat
   source, not a comparison of signed or differentiated laws.

### Arbitrary disjoint block extension, including singleton partitions

On a held-measurable partition of a fixed mask into disjoint blocks
(B), freeze (U_B) in addition to (Y). The complement still
satisfies the literal no-shared-plaquette condition and has exactly
the same strong staples, which depended on (Y) alone. The R154
complement gap therefore remains (ceta), uniformly in (U_B);
if the complement is empty the force covariance is identically zero.
The marginal law of (U_B) inherits the full Poincaré inequality with
the same scale by testing functions depending on (U_B) only. There
is no need to compare a block determinant tilt to product Haar using
a pointwise exponential factor.

For (win T_{U_B}M_B) fixed during the complement integration,
the scalar directional force (wcdot
abla_B F_*) has complement
gradient norm at most (H|w|) by the actual mixed-block Hessian
operator. Applying the complement Poincaré inequality yields the
positive operator bound
[
 operatorname{Cov}(
abla_B F_*mid U_B,Y)
 preceq CH^2eta^{-1} I .
]
Here the tangent vector space is that of the fixed block value;
no transport or averaging of tangent spaces is involved. The
marginal Hessian formula is unchanged with (B) in place of (i),
so its interaction part has norm (O(H+H^2/eta)=O(H)) at large
(eta). The sphere product Ricci operator is still bounded by
a universal constant even for an extensive block. The marginal
Poisson energy and Bochner Hessian bounds above therefore hold
with the same constants for each block.

One must replace the pointwise singleton force estimate in the
variance of (R): (g_B=
abla_B F_*-
abla_B h_B) can have large
pointwise size. Conditional on (U_B,Y), (
abla_B X_B) is
fixed; the operator covariance bound gives
[
 E{|(
abla_B X_B)^*g_B|^2mid U_B,Y}
 le CH^2eta^{-1}|
abla_B X_B|_{
m HS}^2 .
]
Summing over disjoint blocks introduces no multiplicity. Together
with (|
abla g|_{
m op}=O(H)) and the full fiber Poincaré
inequality this gives (|R|_2^2le CH^2eta^{-2} S).
The exact joint-minus-marginal Hessian term is still bounded by
(CHeta^{-1}S). The mixed-pairing identity and the
(O(H/eta)) near-isometry therefore apply to the whole
disjoint-block family, including a partition with one block.
The block version requires disjointness; an overlapping
coordinate cover does not give a product test vector field or
the same argument. A held-measurable block partition causes no
problem because it is fixed throughout the fiber integration.
If the partition depends on (Y), gauge covariance of the
projection as a field of operators also requires the partition
be gauge invariant, or one can use root averaging in the
setting stated in the proof. For predetermined blocks no such
additional selection issue arises.

### Far block maximal correlation

For disjoint blocks (B,C), center (f_B,f_C) under their actual
marginals, and let (D_B=f_B+R_B=operatorname{div}_mu X_B)
and similarly for (C), with each field extended by zero to
other coordinates. Since (X_B) differentiates only (U_B),
(langle D_B,f_C
angle=0). Replacing
(f_C=D_C-R_C) in (langle f_B,f_C
angle
=-langle R_B,f_C
angle) yields
[
 operatorname{Cov}(f_B,f_C)=E[R_BR_C]+
 Elangle
abla_C R_B,X_C
angle .
]
The sign of the second term is **positive**, by weighted
integration by parts. For (C) disjoint from (B),
(
abla_C R_B=-(operatorname{Hess}_{CB} V)X_B). The unmixed
Wilson action and marginal term have no such derivative;
the finite complete interaction read radius (R_*) of (F_*)
makes this zero for (d(B,C)>R_*). Each (R_B) has gradient
support within (R_*) of (B) in the actual conditional,
because the marginal potential and Poisson field depend on
(U_B) alone. The preceding bounds before Poincaré give
(|
abla R_B|_2le CHeta^{-1/2}|f_B|_2).
For (d(B,C)>2R_*) the expanded supports are disjoint at
distance at least (d(B,C)-2R_*). The actual R154 weighted
spatial conditional estimate then gives
[
 |operatorname{Cov}(f_B,f_C)|
 le C(H/eta)^2 e^{-c(d(B,C)-2R_*)/eta^2}
               |f_B|_2|f_C|_2 .
]
The argument passes to arbitrary block (L^2) tests by smooth
density, since its final constant no longer involves derivatives
of the tests. This is conditional on the original strong held
exterior. It does not estimate covariance through that held
exterior or apply to a signed, unconstrained, or successive
independent-conditioned field integration.

As a finite independent check I ran
`python3 -I -B check_additive_divergence_marginal165.py` (exit 0),
using rational Gaussian covariance, exact Wick moments and polynomial
marginal Poisson test fields. It verified 405 exact marginal and
joint divergence pairings, the quadratic cancellation, and the
paired-block mixed identity above.
This check is not a Wilson fiber, but independently checks the
signs and algebra for genuinely correlated joint laws. The analytic
force, gap and uniformity statements are checked against the pinned
arguments above.

Reviewed integrated root proof: additive_fiber165.md blob
7740d0b15477b7b5cea9b72c95fafee832e0a521, including §§4–5.

Signed: native Dot additive_review165, 12 December 2026.
