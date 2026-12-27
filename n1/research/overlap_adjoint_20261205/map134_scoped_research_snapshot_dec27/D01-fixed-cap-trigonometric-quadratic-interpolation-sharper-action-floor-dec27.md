# Sharper exact lattice Sobolev via trigonometric quadratic interpolation, with actual fixed-cap action floors

Signed 947_breaking_scope, Dec27. Original admitted fixed cap unchanged. This strengthens the generic and near rank-one actual localized action guards in `D01-fixed-cap-sharp-curvature-kinetic-explicit-constants-dec27.md` and `D01-rank-one-color-defect-high-action-floor-shell-payment-dec27.md`. The previous accepted discrete Sobolev constant .8208318913 is replaced by 2.3390904037 without any smoothness assumption. This is a genuine deterministic improvement; it does not establish all moderate (A), regular observation, or D01 grade.

## Exact nonlinear scalar interpolation

For nonnegative numbers A,B define J(t)=sqrt(A² cos²(πt/2)+B² sin²(πt/2)). In all cases, including either zero endpoint, J is Lipschitz and
  ∫₀¹ (J')² dt = (π²/8)(A−B)².
Proof for positive A,B: θ=πt/2, J'_θ=(B²−A²)sinθ cosθ/J. By u=tanθ or partial fractions,
  ∫₀^{π/2} sin²θ cos²θ/(A² cos²θ+B² sin²θ) dθ = π/[4(A+B)²].
Multiplication by π/2 and (B²−A²)² gives the stated identity. It extends by direct evaluation when A or B=0, and is trivial both zero. The partial fractions can also be verified from ∫₀^{π/2}(A² cos²+B² sin²)^−1 dθ=π/(2AB) and polynomial division (using continuity A=B).

Let u_x=|ψ_x| for any compact lattice chiral spinor. On x+[0,1]^4 define
 U(x+t)=[Σ_{v∈{0,1}⁴} p_v(t) u_{x+v}²]^{1/2},
 p_v=∏_μ w_{vμ}(tμ), w0=cos²(πt/2), w1=sin²(πt/2).
This is continuous between cubes, compactly supported, piecewise Lipschitz. At fixed other three coordinates it is J(A,B), with A,B the ℓ² norms of corresponding endpoint face values weighted by the same three-coordinate square-root weights. Norm triangle gives
 (A−B)² ≤ Σ_{v⊥} p_{v⊥}(u_{x+v⊥}−u_{x+v⊥+eμ})².
Integrate the exact 1D energy; each other face weight integrates 1/8. Every positive μ edge belongs to eight cubes. Sum over μ and cubes, then covariant scalar Kato gives
  ∫|∇U|² ≤ (π²/8) Σ_{x,μ}|u_{x+eμ}−u_x|² ≤ (π²/4) Wener.
No division at a node, no spin gauge frame needed.

Because all barycentric weights nonnegative,
  ∫U⁴ ≥ ∑_x u_x⁴ × (2∫₀¹ cos⁴(πt/2)dt)^4 = (3/4)^4 ||u||₄⁴.
Taking square root and sharp continuum R4 Sobolev ∫|∇U|²≥4π sqrt(2/3)||U||₄² yields
  Wener/H4 ≥ (9/π) sqrt(2/3) = 2.3390904037010283.
Here H4=||ψ||₄². No continuum limit or relation between fixed coupling and lattice behavior was used. The bound is less than the single-site value W/H4=4 and thus compatible with discreteness.

Exact refinement: the full quartic integral is ⟨n,P1P2P3P4 n⟩ with n_x=u_x², Pμ=.75 I+.125(Sμ+Sμ†) ordinary scalar shifts. The P commute and lie in [.5,1], so quartic ≥||n||₂²−(1/8)Σ||∇μ n||₂². If an actual low-mode nonlinear weighted-gradient bound becomes available this improves the constant further; no such bound assumed here. The diagonal argument above is universally valid.

## New actual fixed-cap action guard

Keep exactly prior independently audited coefficients:
 ε=1/60, f*=4asin(1/240), a0=3ε/2, m=18ε+8a0+6ε²/8,
 c0=(1−m/2−sqrt(1−m))/m²,
 Ae=sqrt(8/3)+f*(sqrt(.75)+sqrt1.5)+sqrt(6ε²/64),
 Be=f*sqrt(36+9ε)+a0 sqrt8,
 Ao=sqrt6+f*(sqrt3+sqrt6), Bo=f*sqrt(144+36ε),
 cW=1−a0/2−f*(24+6ε)/16, cM=5/16+f*/32.
For F2=||F||₂ in actual compact support and finite buffer, M/H4≤f*sqrt6 F2. Let w*=2.3390904037010283, m_F=f*sqrt6 F. Define
 D(F,d)=cW w*−cM m_F−c0[(Ae sqrt(m_F)+Be sqrt(w*))²+(Ao sqrt(m_F)+Bo sqrt(w*))²]−d F.
From original curvature kinetic inequality F2≤F with 26||D_overlapψ||₂²/H4<D(F,sqrt(2/3)) is impossible whenever D positive. Indeed for fixed F, increasing actual W/H4≥w* increases deficit (derivative of positive error ≤c0[Be²+Bo²+(AeBe+AoBo)sqrt(m_F/w*)]); for F≤7.5 its maximum .061005<cW=.962396. F and each residual term monotone. Numeric zero of D(F,sqrt(2/3)) is 2.3449525307373573. Use safe F=2.3, residual tolerance e.g. .02 (check exact positive deficit below); local action > (1−O(f*²))F²/8 = .661 times small chord factor. With actual β~(3/π²)log(1/a) and .97 reserve of strong local action, can take b=.19 (not previous .0095). This remains insufficient for arbitrary order-one real-line analytic sublevel: u^{2/M} at u~a² needs b+4/M>2. No universal M with that strength supplied.

For the near-real-rank-one color guard define d_col=√Σ_x[(|ψ_x|²)^2−Tr P_x²]/H4 exactly as prior. Replace leading d by sqrt3 d_col. At F=7.5, D(F,0)=1.4172427409148192; setting d_col=.10 and residual ≤.03 loses only 1.329038106 (7.5*sqrt3*.10+.03), retains strict .0882 margin. Therefore an actual pure-chiral compact near-null with d_col≤.10 (formerly .002) and 26 residual/H4≤.03 necessarily has F2>7.5 and local action >7.02; same accepted first-inverse shell payment b>2. This is a fiftyfold broader rank-one defect guard, with exact same original cap and measure, subject to previously stated local support and actual assigned strong-threshold rarity requirements. No inference that the actual projected quaternion tangent rank defect implies this single-field d_col guard.

For stronger color co-visibility analysis, exact sitewise real Gram inequality: with P,Q PSD, tr P=p², tr Q=w², tr(PQ)≤λ_max(P)w²; and p⁴−tr(P²)≤2p²(p²−λ_max(P)) because tr(P²)≥λmax². Hence actual *direct* stacked quaternion deficit obeys
  mathcal D=Σ(p²w²−Tr(PQ)) ≥ (1/2)Σ_{p≠0} (p⁴−Tr(P²)) w²/p².
Analogous with p,w interchanged. Actual rank-two test from original note requires this overlap bound to dominate the full sign-semigroup error; this is not equivalent to either field's global d_col. In particular balanced low partner counts or local L4 concentration alone do not guarantee co-visibility on a common hard site.

## Optional stronger universal bound from exact nearest-neighbor quartic cross
Normalize H4=1, let w=Wener/H4, and C=Σ_positive edges u_x²u_y². Ordinary scalar W0≤covariant W. For w<4, energy Cauchy on positive Laplacian gives ⟨u³,W0u⟩≤sqrt(⟨u³,W0u³⟩⟨u,W0u⟩)≤2 sqrt(w), since u nonnegative and ∑u⁶≤1. Expanding the Laplacian yields Σ_edges(u³v+uv³)≥8−4sqrt(w). On other hand Cauchy bounds this sum by sqrt(C(8+2C)), because Σ_edges(u²+v²)²=8+2C. Therefore C≥−2+sqrt(4+(8−4sqrt(w))²/2). In the exact quartic convolution, retain only self and nearest-neighbor coefficients (nonnegative): ∫U⁴≥(.75)^4+2(.125)(.75)^3 C. Sobolev then implies
 w ≥ (16/(π))sqrt(2/3) sqrt[(.75)^4+(.75)^3 C/4].
The RHS lower with explicit C above decreases on w∈[0,4]; unique fixed point 2.4678557579537306. Thus in all cases W/H4≥2.46785575 (>2.33909), with no additional regularity. This can safely use lower constant 2.46 in prior deficit calculations. It is optional and independent of any conditional near-null geometry.
