# R132: dimension-free coherent active-strip displacement price on the actual ungated law

D06 Issue #300 / evidence PR #303, owner Renko6626, native Dot Astra
strip lane (not Codex), original Wilson–Majorana only. Input
7fd7faa32a628a5b95cb378f9ede2b83860b1867; frozen acceptance
496b64b7c802cf87e13431a8b22630ea45a352a2. Companion same-round
`soft_fisher132.md` ef585ed6870a3008441a9dbddedc8f13250d67b9
proves the all-field geodesic Hessian bound used here; original pins R78
`compressed_gibbs_heatbath.md` 69cec95f49d52927e6a12e564e7cd27e2de68d43,
R87 `actual_scalar_source_entropy.md` ef917c7b875f30f4472b435d31505faea48424c1,
R127 `soft127.md` 8befc7180a636b7208879086355386cc75bf18de,
R130 `soft_response130.md` 166c4df2f8e82e7e1467b40d68e73bdcf364ef2f,
R131 `soft_strip_quotient131.md` ee6192af574ff36153a6149be9fdf55751875626.

**Result.** One may make an actual coherent shift of an arbitrary number
of source-facing raw links at a small **total squared geodesic displacement**
cost, not a cost per link, leaving the next thin strip fixed. The full
law likelihood has a dimension-free Rényi bound under every frozen exterior.
It yields an alternative finite-shift test of the literal propagated
source with a polynomial-beta displacement radius. There are explicit
gauge-equivariant shifts in genuine adjoint plaquette directions, not
just gauge redundancy. No response lower, physical W³ band closure,
critical tuning, common D10, new G or scientific score.

## 1. Actual full likelihood moment without an area bound

Use the same original strictly positive **ungated** compressed Wilson
law μ_r ∝ exp(L(U)), L=−βE_W+F_r(D(U)), on the original stored links,
with d~β³logβ, beta=4 log N and selected/observed-mass average. We have
the actual every-field bound from soft_fisher132 §2:
```
 |Hess L[A,A]| ≤ K_d Σ |A_e|²,    K_d=C d .              (1)
```
This is not log concavity and does not apply to the hard-gated law.

Let B,C be adjacent raw inner-facing thin pairs in the actual R130/131
chain. Observe O containing C, the mass and any deterministic roster
of additional frozen raw links. Choose a real tangent array A_e
supported on unfrozen links of B, with coefficients fixed conditional
on O, possibly depending measurably on O. Require Σ|A_e|²≤1; or retain
a deterministic bound S on this sum. Define
```
  T_t(U)_e = exp(t A_e) U_e on the chosen links;
  T_t fixes every other raw coordinate.
```
At fixed O, this is a one-parameter group of Haar-product
measure-preserving maps on the remaining free coordinates, not a
conditional law symmetry. The full physical weight changes by
`Λ_t(U)=exp(L(T_t U)−L(U))`. Conditional on O,
`E[Λ_t|O]=1` by the Haar change of variables. We use the actual
conditional normalizer, not a call to a signed probability or a
comparison of separately fitted score functions.

For any real q≥1, fix U and let h(s)=L(T_s U). The product bi-invariant
geodesic and (1) give h''(s)≥−K_d S for every s∈R. Hence
h(s)+(K_d S/2)s² is globally convex. At t=(1−1/q)·0+(1/q)·qt,
```
 (1−q) h(0)+q h(t) ≤ h(qt) + (K_d S/2) q(q−1)t² .
```
Exponentiate, integrate the actual free-coordinate Haar, and use
its invariance under T_(qt). This yields the literal uniform
conditional moment
```
 E[Λ_t^q | O] ≤ exp[(K_d S/2) q(q−1)t²].                (2)
```
The pushforward-law density is Λ_(−t) with the same bound; the
transpose sign convention does not affect (2). No number of changed
links, interaction-range coloring or worst-field force estimate
appears. In particular t² S≤c/(dβ) permits q≈β with
`||Λ_(±t)||_q≤C` at every frozen exterior. This is a genuine global
likelihood moment, not a pointwise minoration; individual Λ's may
be very small or large. The curved group is respected by true
geodesic paths, and no Hessian of a logarithm on a complex field
or any inverse on a singular Dirac configuration is needed.

## 2. Actual gauge-equivariant coherent directions

For an explicit family, select links of one forward coordinate
direction μ on B for which a complete elementary plaquette in
a plane μν is retained in B. Choose ν a spatial coordinate ≠μ,
and keep only the even (or odd) ν-coordinate of the base vertex.
This uses the even periodic original spatial calendar, so opposite
parallel μ-edges in a μν face have opposite ν parity. A selected
face contains just one shifted edge. Restrict to internal complete
faces; any dangling whisker may be omitted.

Freeze all other stored links along with C and observed mass. At each
selected link base x choose a complete elementary reference loop
in a plane of two spatial directions both distinct from μ. This
reference requires only frozen coordinates; it can be retained
in a full slice adjacent to e. For temporal links at thin endpoint
use only those with the needed complete B face and full slice.
Let K_x be the gauge holonomy of that frozen reference, based at x.
The vector a_x corresponding to the skew part of its real adjoint
matrix Ad(K_x), via the SO(3) cross-product identification, is a
real imaginary-quaternion vector (constant normalization).
It depends only on frozen fields, is center blind, and transforms
by Ad(g_x) under original local site gauge. Take any bounded
deterministic real weights ω_e, e.g. a chosen spatial Fourier
quadrature; set
```
 A_e = ω_e a_x / sqrt(Σ_{e'} |ω_{e'} a_(x')|²)
```
with zero array if the denominator vanishes. This is an admissible
O-adapted array of total squared norm at most 1. It gives shift
T_t commuting with local gauge transformations, so the displaced
source test is gauge invariant. No discontinuous reference lift
for a winding label is differentiated.

At finite cutoff, for a nonzero weight and one such frozen elementary
reference loop, its adjoint skew part is nonzero almost surely under
the original positive law: a complete nondegenerate four-edge
Haar plaquette product has continuous Haar distribution under the
reference and the physical law has a positive density. The adjoint
identity and rotations by π are Haar-null. Given the frozen fields
and all other selected free links, the one remaining link has a
strictly positive Haar density. For 0<|t|<1, nonzero A_e yields
a non-central SU(2) multiplier. Its designated full μν plaquette
half-trace before and after shift is a pair of distinct real linear
forms on the unit quaternion coordinate; their values are also
not negatives of the same form because the multiplier is not ±1.
The equality of the squared forms is Haar-null, being contained
in two proper great subspheres. Since the adjoint trace is
4c_p²−1, this gives a genuine adjoint-plaquette change almost
surely for each nonzero weighted selected link. Finite union
gives simultaneous changes of these selected plaquettes.
This establishes that the shift experiment has real adjoint
degrees of freedom; it gives no lower size or phase change of
the conditioned mass score. A local pure gauge transformation
would not change these traces.

## 3. Source-square stability from the true layer loss

Write F for the actual original antisymmetric four-run source,
f=E[F|B,m], g=E[F|C,m]=E[f|C,m], e=E|f|² and
`ell=E|f−g|²=e−e_next`. The real and imaginary quadratures
are those of R127, or the single real p=0 mark. The true
source-independent frozen O may include any of the permitted
raw coordinates, and T_t always fixes C,m. Therefore
```
 D_t := E|f(T_t U)−f(U)|²
       ≤ 2 ell + 2 E[Λ_(−t) |f−g|²].                    (3)
```
This is not the R129 many-switch test and uses no same-law redraw
assumption for T_t. The second expectation is precisely the
pushforward of the original law under the deterministic/frozen
adaptive Haar shift. For source-square tilted input ν=|f|²μ/e,
`E_ν |1−f(T_t U)/f(U)|² ≤ D_t/e` (ignore f=0 in ν); thus
(3) also controls the actual phase change away from zeros.

Use q≥2 and p>2q/(q−1). At each selected or admitted individual
mass, apply Hölder and interpolation between L² and L^p with
`theta=1/(q(1−2/p)) ∈ (0,1)`:
```
 E_m[Λ_(−t)|f−g|²]
 ≤ exp[K_d S(q−1)t²/2]
      ell_m^(1−theta) ||f−g||_(p,m)^(2 theta).           (4)
```
R87's direct MGF (6) and bounded source profile normalize the
actual four-run so that, for p=ceil(beta)+8 in this range,
`||f−g||_(p,m)²≤4||F||_(p,m)²≤C p B'_m` by conditional
Jensen. For the admitted observed-mass prior, **apply (4) first
at individual mass**, then use Hölder on the mass integral:
```
 ∫ ell_m^(1−theta) (C p B'_m)^theta dπ(m)
 ≤ ell^(1−theta) (C p ∫B'_m dπ)^theta .
```
Only the linear coefficient average from R87 is used; no
higher moment of B'_m or fitted mass-mixture covariance.

Now take q=p=ceil(beta)+8 and t² S≤c/(d q). On any physical
surviving layer e≥c' W², with W>=c/N and the actual
M=C p B' (selected or linearly averaged) at most polyβ,
`(M/e)^theta≤C`, since log(M/e)=O(log N) and θ=O(1/β).
Equations (3),(4) thus give the dimension-free normalized bound
```
 D_t/e ≤ C (ell/e)^(1−theta),     theta=1/(q−2).         (5)
```
If ell=0, the equality of f and g holds a.s. and transfer of
null sets by (2) gives D_t=0 as well. The constant is uniform
over all admissible arrays and frozen choices as above.
Cumulative budget of the true raw loss is still
Σ ell_j/e_j≤2log(1/W)+O(logβ), by R130/131. There are on the
order of 1/(WH) active transitions, H=O(β²logβ).
On all but any fixed exceptional fraction of those layers,
(5) implies D_t/e≤C WH log(1/W) whenever this threshold is
below 1 (otherwise the assertion is trivial). Indeed its
power 1−θ differs by at most a bounded factor there since
W≥c/N. Thus whole-strip actual coherent shifts can be probed at
total displacement radius O((dβ)^−1/2), with normalized
source-square risk stable at the physical propagation rate
on most surviving layers.

Conversely a uniform actual lower D_t/e≥W^(1−η) on a fixed
positive fraction of layers with η>0 (and some allowed shift
per layer) forces ell/e≥(W^(1−η)/C)^(1/(1−θ)).
On W>=c/N the exponent correction costs at most a constant;
Σ ell/e then exceeds O(log(1/W)) by the same power criterion
as R127. This would pay the actual physical V_p=o(W³). The
needed lower is **not established**. Do not infer phase loss
from many changed traces alone.

## 4. The full finite-shift response survives local adjoint compression

Keep the normalized arrays of §2 with their complete perpendicular
reference loops **inside B**, so that the induced transformation of
the B roster is a deterministic function of that roster alone and
commutes with multiplication by every local center sign. Frozen
outside variables do not enter its array. Let Z_B=(X_B,w_B,m),
fhat=P_ZB f, and G_B be the R131 good event of all complete internal
fundamental faces of B. R131 gives
`||f−fhat||²≤E_B≤polyβ D N^−3.8653125`, with the local strip width D,
selected mass or linear mass average. This is a same-law estimate.

Use the same q,p and shift as §3. For h=f−fhat the Hölder
and interpolation argument (4), with ||h||_(p,m)²≤Cp B'_m,
gives
```
 ||h ∘ T_t||² ≤ C E_B^(1−theta) (C p B')^theta
              ≤ polyβ D N^−3.8653125 .                 (6)
```
The last step uses the explicit monotone upper bound on E_B,
not the logarithm of a potentially much smaller actual error;
theta=O(1/β) and log N=β/4. The same linear mass integral
is used, never a higher moment of a fitted score. Thus normalized
square-root differences between D_t(f) and D_t(fhat) are
paid at the full local syndrome exponent by the triangle
inequality for h∘T_t−h. One may not simply assert T_t is
measure preserving under μ_r.

There is a further genuine reduced-shift projection. The function
Q_t=fhat(T_t U) depends on raw B only and is invariant under its
restriction of the global-flat center cochain group, since T_t
commutes with every center sign and fhat is global-flat invariant.
The R131 full B orbit quotient (X_B,w_B,χ_B) is exact a.s. On G_B,
χ_B is fixed, hence Q_t is already a function of Z_B there
(regardless of the signs of faces **after** the shift).
Set `qhat_t=P_ZB Q_t` in the true ungated law, not a fitted
shift of reference winding representatives. To pay its projection
error, take p1=floor(p/2) and keep q=p=ceilβ+8; late p1>2 and
p1 q/(q−1)≤p. Equation (2) and Hölder give
```
 ||Q_t||_(p1,m)² ≤ ||Λ_(−t)||_(q,m)^(2/p1)
                     ||fhat||_(p1 q/(q−1),m)²
                  ≤ C p B'_m .
```
No absolute sup of fhat at a rare arbitrary gate representative
is used. By R131's same-law local good-event variance lemma
applied to Q_t, P(G_B^c)≤CD N^−3.8653125, so
```
 ||Q_t − qhat_t||_(2,m)² ≤ 5 ||Q_t||_(p1,m)²
                           P_m(G_B^c)^(1−2/p1)
                  ≤ polyβ D N^−3.8653125              (7)
```
with the same bound by linear mass average. The exponent correction
again costs only a constant. Thus the true reduced observed
response norm `||qhat_t−fhat||²` differs at square-root level
from D_t(f) by O(sqrt(polyβ D N^−3.8653125)).
This is a conditional reduced prediction of the displaced score,
not an assertion that a deterministic reduced Markov chain exists
or that the arbitrary Borel winding rule is smooth.

On physical W~a survival, e_j≥cW², over O(1/(WH)) layers with
D≤H, equations (6),(7) give squared sum of normalized
square-root errors ≤polyβ W^−3 N^−3.8653125=o(1).
A sufficient individual true reduced shift response lower
W^(1−eta) on a fixed positive fraction of layers is robust to
this error; conversely (5) forces the same most-layer stability
bound there. Indeed even the individual squared normalized
error O(polyβ D W^−2 N^−3.8653125) is o(W) for W≥c/N.
No new cumulative estimate for raw loss is assumed.

## 5. Scope

The argument uses true source-facing raw adjoints through
gauge-equivariant reference directions, no transfer of conditional
scores between gated and ungated laws. The same-law quotient error is paid in §4 for the explicit B-internal
reference shifts, without differentiating fhat or claiming a deterministic
reduced shift map globally. The actual
low-energy scalar estimate, angular H3, tuned trajectory and common
D10 remain open. The finite companion check replays exact
Haar-bijection moment cancellation, secant algebra and the true
noncentral quaternion linear forms; it is not a formalization of
the group Hessian or probability/continuum limit. The source
potential and direction norm in (2) are the actual original
compressed Wilson ones, relying on the separately audited
companion Hessian proof, not a bounded-field surrogate.


**Execution receipt (native Dot).** `python -I -B
verify_soft_coherent_shift132.py` exited 0: six immutable inputs,
1536 exact arbitrary finite Haar-bijection likelihood and
change-of-variable checks, 512 semiconvex secants including equality
at negative quadratic curvature, 6336 exact rational noncentral
quaternion linear-form/gauge-equivariance checks (finite Cayley
samples, not claiming identical analytic displacement time),
960 native even-roster face/reference checks. Strict Lean 4.36
mathlib `lake env lean -t0 -DwarningAsError=true
SoftCoherentShift132.lean` exited 0 after selecting the cached
Real.Sqrt import and correcting convexity elaboration/ring rewrites.
Both `semiconvexSecant` (actual convex-function extrapolation) and
`likelihoodMoment` (finite true-bijection reindexing) report only
propext, Classical.choice, and Quot.sound; no sorryAx. The
continuous conditional Haar integration, geodesic action Hessian,
and same-law source estimates above are analytical.
