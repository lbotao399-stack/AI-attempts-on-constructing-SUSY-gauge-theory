# R168: two genuine separated decimations keep a bounded fermion Hessian

Original Wilson–Majorana D06 Issue #300 / PR #303, operator Renko6626,
native Dot /root/second_hessian168. Input b18b48ca714ddd9d532e386022dbe32c006bfd05,
frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. Read exact R165
retained_fermion_hessian165.md 8cee5ac717ed2d3facd0214323414b976f412643,
retained_gauge_schur165.md 46278eb57ea0f650b9123cbc93c4525967306aef,
R167 coherent_retained_singleton167.md d381822f38841d79237cf58e599a194c8a1a8dd0,
and same-round adaptive_retained_mask168.md for the true separated
second-fiber joint diffusion gap. Same normalized smooth positive
representative μ_* and its declared real profiles. No signed conditional
law, adaptive-selection derivative, or global second-color claim.

**Result.** Fix the actual first mask and a star-disjoint second mask
on a fixed certified open branch: each second link satisfies the
coherent cone (with open margin in held data) and the unaffected first
staples remain strong. On that branch the second integrated density
equals the literal twice-integrated pure gauge density times
exp(F₂). Its true simultaneous mass and remaining-link Hessian
satisfies ||Hess F₂|| ≤ C(1+log β)² with no volume factor. The true
second mass prediction is ∂_h F₂ = E[E(q_h|first exterior)|second
exterior]. Bounds are at the actual normalized positive law, not a
replacement by the product gauge law.

## Local pure gauge derivatives and the exact maximizing alignment

Denote the held variables after both integrations by Y and the second
variables by U_e. The exact first pure-gauge marginal on the second
fiber separates as a held factor times exp(Σ_e g_e(Y,U_e)), since
a first edited star and an unintegrated face meet at most one second
editable link. Each g_e is a sum of at most six terms of the precise
R167 kind: log Z_vMF(β r_A(U_e)), with
r_A(U_e)=sqrt(|A|²+1+2 A·U_e)≥1 throughout the sphere on the certified
branch, or β D·U_e. The coefficients are smooth functions of a
bounded-radius held stencil, have all fixed-order bounded derivatives
there, and each held link belongs to only boundedly many stencils.

The normalized functions g_e/β have uniformly bounded derivatives
through order four. For clarity, write c for the single reference
spherical radial coordinate. Uniform vMF Laplace estimates give
E(1−c)^k ≤ C_k κ^(-k) for fixed k and κ≥β: integrate the Gaussian
angle tail with normalization ≥C exp(κ)κ^(-3/2), using
1−cos θ comparable to θ² on [0,π]. The k-th derivative of log Z
is its real cumulant of c, for k≥1, by differentiating the finite
normalized integral. For k≥2 replace c by c−1 (cumulants then
unchanged), so the centered moment-product expansion gives
O_k(κ^(-k)); also E c−1=O(κ^-1). Consequently log Z(β r)−β r
has bounded first through fourth derivatives, by the local chain rule.
Its possibly β-dependent additive constant is never differentiated.

The R167 cap, antipodal cap, and annulus bounds apply to g_e/β
itself with the fermion correction set to zero. In particular, the
cap about the cone witness b is geodesically convex, and g_e/β
is uniformly strictly concave on it. The inward radial derivative
is positive uniformly on the boundary, by the polar directional
proof in R167; the annulus has no critical point, and positive
Laplacian throughout the antipodal cap precludes an interior
maximum there. Thus there is a unique maximizer b_e(Y) in the
interior of the favorable cap. The uniform second-derivative
bound and inward boundary derivative show that b_e is at least
a fixed distance from that boundary: the norm of the derivative
at a boundary point cannot drop from a fixed positive value to
zero in a distance smaller than a fixed constant. Concavity on
the cap gives a quadratic energy drop there, and the maximum
outside the cap is at its boundary. Hence for all U_e,
g_e(Y,b_e)−g_e(Y,U_e)≥c β d(U_e,b_e)², with a uniform c>0.
The smooth implicit-function theorem on the sphere at the maximum
uses the inverse Hessian of g_e/β bounded by a constant, yielding
uniform local first/second derivatives of b_e in its bounded
held stencil. Uniqueness identifies these maps on chart overlaps.
Uniformity of these bounds uses the margin and does not depend on
smoothly selecting a cone witness.

Align by the product Haar isometry U_e=b_e(Y) w_e. Call the
aligned gauge sum g and the aligned original first relative correction
F̂₁. Along a product-geodesic held variation a and linear mass
variation h, put M=||(h,a)||₂ and ℓ_e=||a restricted to e's fixed
held stencil||₂. We have Σ_e ℓ_e²≤C||a||², rather than any bound
scaling with the number of active links. The aligned g_e has
∇_w g_e(Y,1)=0 identically. Its first and second held-direction
derivatives therefore also have zero w gradient at 1. Local bounds
through fourth order and the mode derivative estimates yield
    |∇_w g_e′(w)| ≤ C β ℓ_e d(w,1),
    |g_e″(w)−g_e″(1)| ≤ C β ℓ_e² d(w,1)².
The second formula uses differentiation of the stationarity
identity twice, then a bounded w Hessian of g_e″; first and second
held derivatives here are along the indicated geodesic. Global
sphere diameter and uniform local coordinate derivatives suffice
for both inequalities.

## Actual-vs-reference score estimates and the second normalized quotient

We need the uniform **one-link** directional bound on F₁ before
using its Hessian. The R165 first log-ratio differentiated in a
single retained link e is E_* F̂′ plus
Σ_j κ_j′(E_*c_j−E_0 c_j). At most a fixed number of first stars
have nonzero derivatives under that single-link variation. The
aligned direct derivative F̂′ comprises only the held e velocity
and its affected first velocities (uniformly bounded by the strong
staple denominator); uniform original one-link fermion force
bounds it by a constant. Also κ_j′=O(β) and both true/reference
E(1−c_j)≤C/β by the R165 one-link bounded tilt. Thus
|∂_e F₁|≤C uniformly for a unit direction. This preserves a
uniform bound on the oscillation of F₁ when only a single second
variable is changed. The already proved whole R165 Hessian bound
||Hess F₁||≤H with H=C(1+log β)² is kept separately.

Use 0 and * for the normalized second fiber reference with density
proportional to exp(g) and its actual density proportional to
exp(g+F̂₁), respectively. The reference has uniform
E d(w_e,1)²≤C/β by the preceding Gaussian energy drop and a matching
lower normalization from a β^-1/2 cap about the mode. The actual
single-coordinate conditional is a bounded tilt of the same
reference (by the one-link F₁ oscillation just proved), so the
same second moment holds for its full marginal. Both reference and
true joint second conditional gaps are ≥cβ: for reference the
R167 one-link proof with zero fermion term plus product tensorization,
and for * the same-round actual selected-mask proof.

Using the local derivative bounds gives
    Var_{*,0}(g′) ≤ C||a||²,
    |E_* g″−E_0 g″| ≤ C||a||².
The first inequality uses the gap and
E||∇g′||²≤CβΣ_e ℓ_e²; for the second subtract the held constants
Σ_e g_e″(1) before applying the second moment, not a bound on the
absolute uncentered sum. The aligned second derivative F̂₁″ is
bounded by C H M²: apply the complete first retained Hessian to
the aligned tangent, whose ℓ² norm is O(M), and its one-link force
to the aligned acceleration, whose ℓ¹ norm is O(||a||²) by local
mode derivative incidence. For the first derivative,
||∇_w F̂₁′||≤CH M, using the same Hessian and differentiating the
mode velocities as left-invariant Killing fields along w, with
derivative norm at most Cℓ_e in each link. Thus
Var_* F̂₁′≤CH² M²/β. No absolute mixed Hessian row sum is needed.

The exact twice-retained fermion part is
    F₂ = log ∫exp(g+F̂₁)dw − log ∫exp(g)dw.
Its Hessian evaluation is exactly
    E_* F̂₁″ + (E_*g″−E_0g″)
       + Var_*(g′+F̂₁′)−Var_0(g′).
The preceding estimates and Cauchy give |F₂″|≤CH M², since
H/√β→0, and polarization yields the joint operator bound. When
the varied parameter is purely mass all gauge terms and mode
alignments are independent of it, so the same normalized quotient
differentiates to E_* ∂_h F₁. This is exactly the twice-retained
mass prediction. In a mass/remaining-link mixed derivative the
normalizer correction is O(H/√β) and in two mass directions it is
O(H²/β), by the same covariance estimates; the aligned explicit
second F̂₁ derivative is not to be dropped.

No probability estimate for simultaneous coherent cones, comparison
of the full retained gauge Hessian to a fixed flat field, third-step
iteration, source endpoint alignment, or D06 closure follows. In
particular one integrates a fixed star-disjoint selection on a
certified open fiber branch; this does not differentiate the hard
selection rule or transfer marked derivatives between distinct
positive representatives.
