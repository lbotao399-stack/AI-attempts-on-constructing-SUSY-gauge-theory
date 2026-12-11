# R143 — gauge-horizontal reduction of the actual Wilson mass shear

D06 Issue #300 / evidence PR #303, original Wilson–Majorana, human operator Renko6626, native Dot mathematical lane. Input 41a17e049f56517b1c030b02245c9317ada14cea, frozen D06 acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. R134 smooth positive gauge-invariant fundamental representative, original strict inner-subpole homogeneous real masses, physical all-AP centering and comparison unchanged. β=4 log N, a=P/N at fixed positive physical P or P~√N. No new physical regulator, Codex, posting, claim at a tuned root, or continuum theorem.

**Result.** Gauge invariance supplies a bounded, one-step *specific annihilator* of the entire original mass-source resolvent at every actual grid momentum. Without presuming that the original Hodge heat preserves arbitrary horizontal one-forms, it (i) pays the nonhorizontal, above-singular-value part of both ends of the R142 bare shear contact and of a proper subset of the central virtual shear, at the long selected/per-mass-centered-average clock, and (ii) allows an exact penalized realization with *all* propagating low modes approximately horizontal, not just its source endpoints. Neither controls the surviving neutral response.

## 1. An exact one-link Noether identity at every actual spatial character

Actual source and generator: R134 `collective134.md`, `clip_entropy134.md` for gauge invariance of F_c and its local mass derivatives; R138 `shell138.md` §4 for weighted H₀=d* d, H₁=d d*+d* d; R141 `hodge141.md` §1 for the full anchored translation character Hilbert space, R141 split note, R142 static/retardation notes for actual inputs and clocks. Immutable replay pins below. Write K for the one-form fiber: four link orientations with three tangent coordinates, each a function of the **whole** actual compact field. For w∈K define its color divergence into L²(μ_c;𝔰𝔲(2)_ℂ):
```
 V(k)w = Σ_j [Ad_(U_(0,j)) w_j − exp(−i k_j) τ_(-e_j) w_j].
```
Use the left-trivialization U⁻¹δU, the same orthonormal-frame convention throughout; a right-frame convention unitarily conjugates this formula. Derivation: a vertex variation η changes link (x,j) by U⁻¹δU=Ad_(U⁻¹)η_x−η_(x+e_j). Pair against the one-form entry |Λ|^-1/2 exp(ik·x)τ_x w_j and collect the η_x coefficient. After unanchoring the common character and translation one gets exactly V(k)w. The gauge parameters are physical periodic site rotations of the adjoint color problem, not a change of the fermionic AP history. Multiplication by Ad and translations are unitary in the indicated spaces; every fixed-order directional derivative of V is bounded independently of N, on a complex strip of constant width. This operator is a contracted local gauge variation, **not** the scalar Hilbert adjoint d*.

At an actual grid k, g_k is the centered Fourier sum of the gauge-invariant local mass marks. The product field metric and density are preserved by every site gauge, and the corresponding pullbacks commute with H₀. Thus (H₀+ζ)⁻¹g_k is invariant, and its gradient annihilates every fundamental gauge generator. More formally H₁ d=d H₀ on smooth cores, the compact elliptic spectral theorem passes this to the resolvent, and the R141 character isometry identifies the gradient with
```
 w(k,ζ)=[H(k)+ζ]⁻¹ v(k),       V(k) w(k,ζ)=0.                        (1)
```
This holds for every nonreal resolvent parameter off the negative spectrum and every positive real ζ; the heat analogue follows by the same intertwiner. In particular spectral functions of H(k) applied to this source are horizontal. No such statement is asserted about an arbitrary one-form in ker V or a bare action Hessian.

## 2. Recovering the first TWO Noether derivatives from actual grid values

At H=H(0) let G=(H+ζ)⁻¹ on the R142 contours Γ_(1/T), T=s,t original clocks, h=|ζ|≥1/T. Fix an integer direction d in the relevant axial/diagonal proper orbits, or individual axes. Taylor coefficients use 1/j!: w(ξd)=w₀+ξw₁+ξ²w₂+…, V(ξd)=V₀+ξV₁+ξ²V₂+…, v_j,J_j as R142. Let R=Cβ²L, L=1+logβ, D=C L⁴, A=β+R²L², M=M_m the source susceptibility bound for this mass. R142 §1 gives a disc ρ=c/√(AT) about zero, uniformly in ζ on its contour, on which the analytic family w is bounded by C√T U_T, U_T²≤TD+R²D/A. The bound need only be polynomial in N here. Shrink the radius by a constant if needed.

One may **not** differentiate (1) as if proved off grid. Instead Φ(ξ)=V(ξd)w(ξd,ζ) is norm analytic on that disc and vanishes at all (2π/N)j with |j|≤m, for every fixed m eventually. Let Δ=2π/N. The scalar-coefficient interpolation derivative weights for derivative l=1,2 at these 2m+1 nodes are O_m(Δ^-l). They differentiate the Taylor polynomial through degree 2m exactly. The Taylor remainder at each node is at most C_m sup||Φ||·(mΔ/ρ)^(2m+1), by a geometric Cauchy tail (with radius shrunk by a constant); the same vector inequality follows directly or by duality. Now ρ^-1 grows at most as N^(2/3) times polylog N, so Δ/ρ≤N^(-1/3)polylog N even on the longer clock (better on the joint calendar). For every p choose m=m_p fixed, obtaining ||Φ'(0)||+||Φ''(0)||≤C_p N^-p uniformly in ζ on both contours/masses. At order zero (1) is exact. Hence
```
 V₀ w₁ = −V₁ w₀                  + O_p(N^-p),
 V₀ w₂ = −V₁ w₁ − V₂ w₀          + O_p(N^-p).                       (2)
```
This uses no off-grid gauge equality or positivity. The errors can be multiplied by any fixed polynomial in N and integrated with the bounded contour weight. The conjugate-frequency dual obeys the adjoint relation. The phases in V₁ are important: w₁ itself need not be horizontal.

## 3. Payment in the ORIGINAL unpenalized traceless shear

Let Q_σ=1_[σ,∞)(|V₀|), P_σ=I−Q_σ, so ||Q_σ y||≤σ⁻¹||V₀ y|| for any y, with no assumption on the small singular values. At a fixed mass R142 gives ||w₀||≤C√M/√h, ||w₁||≤C B₁/h, B₁=R√D+√A√M, ||C_ij||≤CA, with C_ij=∂i∂j J(0)/2. From (2):
```
 ||Q_σ w₁|| ≤ C σ^-1(√M/√h+N^-p).
```
In every original R142 bare contact w_i(barζ)* C_jk w_l(ζ), replace both endpoints by P_σ w_i, P_σ w_l. Subtract one end at a time, without moving P_σ across C_jk. The modulus of the error, ignoring a uniformly negligible N^-p remainder, is ≤C σ^-1 A B₁√M h^(-3/2). After both weighted contour integrals at angular price a² this is at most
```
 C σ^-1 a² t^(3/2) A B₁√M .
```
Here t≤C a^(-4/3) β^(-6−15/48−2η)L^-2 for fixed η>0, from the original long selected clock. A≤Cβ⁴L⁴, B₁≤Cβ²(L³+L²√M). At a selected mass M=O(β^15/16), or averaged only after the distinct per-mass calculation (Jensen for √M), the unprojected prefactor is O(β^(-81/32−3η) polylog β). Therefore **σ=β^(-5/2)** is admissible: the price is O(β^(-1/32−3η) polylog β)=o(1). The statement acts on all finite traceless diagonal/shear contractions, not only their unsplit sum. Exact range projections need not be local.

There is a separately paid part of the original **virtual** shear. In a single orbit direction d put U=J₂(d)w₀, Z=J₁(d)w₁, Y=U+Z, z=G Y. The exact second-order inverse equation is w₂=G v₂−z. By (2), ||G||≤C/h, ||v₂||≤C R²√D and bounded V derivatives,
```
 ||Q_σ z|| ≤ C σ^-1[(R²√D+B₁)/h +√M/√h+N^-p].
```
Thus the part U(barζ)*Q_σ z(ζ) of Y(barζ)*G Y(ζ) costs, after heat inversion and a², at most
```
 C σ^-1 a² A [√M (R²√D+B₁) t^(3/2) + M t] + negligible.
```
The leading selected/centered-average price is O(σ^-1 β^(-1−3η) polylog β): the largest coefficient A R²√D √M has β-power 8+15/32. The t term has a positive power of a. Hence **σ=β^-1** is admissible here. The reflected dual part z(barζ)*Q_σ U(ζ) is paid by the same estimate. This also extends by polarization to any fixed bounded real symmetric strain: use coordinate axes and pair sums in (2), a finite roster of integer d. For a symmetric writing, replace Y_L GY by half the sum of its two identical left/right expressions, then remove the corresponding half bare-curvature term from each. In particular this does *not* discard the full central propagation or two copies of the same error. The uneliminated high-divergence contribution near that internal output can still couple to the explicit first hopping current Z; nor are the low-divergence bare curvature endpoints paid. Costs are at each clock separately, not cancellation between unrelated sources. Little-o claimed only on the longer selected/centered-average calendar for this section.

## 4. Exactly equivalent gauge penalty shrinks the propagating sector for all strict masses

At each true grid momentum introduce solely as a mathematical representation (not a change of the action or the AP source)
```
 H_α(k)=H(k)+α V(k)*V(k),       0≤α=A.
```
By (1) the solution of the unmodified resolvent equation solves the penalized one with precisely the same v(k). Bounded positive perturbation and uniqueness at positive or complex resolvent frequencies prove equality of the two **forced vectors** on that grid, not of the inverse operators on other inputs. Uniqueness of the Laplace transform, or the original heat curve which stays horizontal, gives identity of mass heat responses at all actual grid points. For arbitrary α (even large), this on-grid identity remains exact; the price below claims only α=A. This is weaker than claiming preservation of every horizontal one-form. No commutation of H and |V| is needed.

For twists, the analytic added term is α V(conjugate k)*V(k). It has spatial range ≤2, bounded by Cα on the real torus and the R141 narrow complex strip. Its derivatives of all fixed orders are bounded by C_j α. H_α(k)≥−δ on the real torus (δ=CA/N²) since its added term is positive and the original interpolation has this lower bound. Thus the normalized J₁ form inequality of R141 is unchanged up to constants: at a unit vector, use positivity up to δ and Taylor's bound C(A+α) on its scalar second derivative at all real twists; optimize the linear displacement in both signs, yielding C√(A+α)√(<H_α>x+δ) at zero, with polarization as in the original split lemma. Equivalently the added V derivative is directly bounded by C√α(||H_α(0)^1/2 x||·||y||+||x||·||H_α(0)^1/2 y||) because H(0)≥0. Second and higher hopping vertices have the same bounds C(β+R^j L²) for j≥2, and v is unchanged. The inverse-energy v₀ estimate follows from exact on-grid equality. One must use the enlarged short-range operator bound C(β+α), not claim the full perturbed Hessian is Cβ.

To identify the actual fourth jet, the real lower bound and ||sym(H_α(k+iy)−H_α(k))||≤C(A+α)|y|² on |y|≤c/R give the same R141 complex heat estimate. Since A+α≤CβR² eventually, the **original** clocks and tail argument still de-alias both full heat jets to their identical true grid observable; no equality of off-grid jets is necessary beyond O_p(N^-p). The same R142 normalized disc estimates therefore apply with H replaced throughout by H_α, A up to constants. Take its zero-momentum spectral projection Π_α=1_[0,λ*](H_α(0)). For its WHOLE range,
```
 ||V₀ Π_α|| ≤ √(λ*/A),             ||Q_σ Π_α|| ≤ σ^-1 √(λ*/A).       (3)
```
Indeed A||V₀y||²≤<y,H_α(0)y>≤λ*||y||² there. Apply the R142 *corrected* Schur result, including the static high inverse, dressed source, endpoint terms and ordered convolution as stated there. Its propagating low-space operators then live entirely in Π_α. Use λ*=a β^(6+15/32+2η+ε) at selected/centered-average masses, λ*=a^(1/2) β^(1+ε) at every strict mass. Both earlier-clock requirements remain exactly those of R142 since the original times are used. Thus the norm of the actual one-step gauge divergence of **every normalized vector in the retained propagating space** is O(a^1/2 poly(β)) or O(a^1/4 poly(β)), respectively, despite possible coupling through static high-mode virtual corrections. No singular gap for covariant divergence has been assumed. This is a restriction on an equivalent representation of the propagating sector, not the false claim that all original low H-eigenmodes have small divergence. Static renormalizations, the frequency correction, and the neutral traceless low shear-minus-shear and retained slow covariance still survive. The stochastic frequency is not physical OS energy. No D06 credit/grade or mainline rotation conclusion follows.

**Evidence.** `python3 -I -B r143_hodge/verify_gauss_ward143.py`; actual native Lean 4.36 in pinned audit project with `lake env lean -t0 -DwarningAsError=true .../GaussWard143.lean`. Finite algebra, counterguards and exponents only, not a formal Wilson continuum proof. Strict Lean's initial attempt exposed a missing real import and an ambiguous numeral type in the second grid check; explicit rational annotation and available native import fixed them. Seven final declarations (no nonstandard axioms).
