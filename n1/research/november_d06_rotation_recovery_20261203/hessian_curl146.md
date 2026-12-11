# R146: individual-source Hessian transport and the vertical equation for the complete Wilson mass jets

Original Wilson–Majorana D06 (Issue #300; evidence PR #303). Human operator Renko6626, native Dot mathematical lane. Input 5629b37c6833701d09f9aa69b63a32b11fba22be; frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Use the true R134 smooth positive fundamental representative, real homogeneous strict inner-subpole mass, centered at that very mass. Admissible even all-AP tori, V=N⁴, β=4 log N, a=P/N with fixed P>0 or P comparable to √N. No replacement of the signed physical law by a stochastic dynamics, no change to matching and external source. Source pins are checked in the companion program.

## 1. Spatial decay for both Hessian slots, without evolving a two-form

Put Lβ=1+log β, R=Cβ²Lβ, D=C Lβ⁴, A=β+R²Lβ². The weighted de Rham H₀=d* d and H₁=dd*+d*d on M=SU(2)^(4V) come from the actual density. The source f_z=∂_(m_z)F_c−E_m∂_(m_z)F_c is smooth, gauge invariant, translated from the mark at zero, and df_z has support **in its link index** within CR of z (not a compactly supported field-space function). Its norm squared is ≤D: exact torus Parseval over v(k) from R141 §1 gives V⁻¹ Σ_grid ‖v(k)‖²=‖df_z‖² by stationarity. Write F_z=(H₀+ζ)⁻¹f_z, W_z=dF_z=(H₁+ζ)⁻¹df_z. Work on either R142 Hankel contour Γ_(1/T), T=s or t, with h=|ζ|≥1/T, |arg ζ|≤θ<π, fixed θ>π/2. Denote superpolynomial in N by sp uniformly in ζ, m on the indicated calendars (constants for each requested exponent).

For stored anchor x of link e, let χ_z(e)=dist∞_torus(x,z), an integer 1-Lipschitz function. Write H₁=D₀+J on full one-forms, D₀ weighted rough connection Laplacian plus Ricci, preserving stored index. The twists H(u)=exp(iuχ)H₁ exp(−iuχ) have the same D₀. For real u they are genuinely nonnegative by unitarity. The two **actual** pieces J_g,J_f have, respectively, range O(1), O(R) and full operator norm Cβ, C Lβ² by R134 and R141 split. Their conjugates by exp(iuχ) are trigonometric polynomials in u, of those degrees, since a block acquires exp(iu(χ(e)−χ(f))). Real-axis supremum norms are unchanged by unitarity. Scalar Bernstein against unit vector/dual (or cutoff-kernel proof of R141), then complex strip continuation, gives ‖J''(u)‖≤CA on |Im u|≤c/R. This avoids estimating absolute block row sums. For form-domain v, apply positivity for every real u and Taylor with this real-axis bound to h₁(v)+u⟨v,J'(0)v⟩+CAu²‖v‖². Testing both signs, minimizing, gives |⟨v,J'(0)v⟩|≤C√A‖v‖√h₁(v), also for complex v. With K_h=H₁+h, the sandwiched selfadjoint first derivative has norm ≤C√(A/h). For γ=c_θ min(1/R,√(h/A)), the relative change at u=−iγ is ≤C(γ√(A/h)+Aγ²/h). The sector resolvent sandwiched by K_h^½ costs C_θ; choose c_θ small, invert by Neumann. Since exp(γχ) restricted to df_z costs exp(CγR)≤C, the resulting solution obeys
~~~
 ‖K_h^½ exp(γχ) W_z‖ ≤ C h^−½ ‖df_z‖,
 ‖exp(γχ) W_z‖ ≤ C h^−1 ‖df_z‖.
~~~
All full weights are bounded invertible at each finite N and commute with D₀ (including nonlinear drift), so the sandwiched inverse is the actual resolvent on its common operator domain. On M the product connection preserves e and the weights have no field derivative. The R138 Weitzenböck form bound ‖∇y‖²≤h₁(y)+Cβ‖y‖² now controls the weighted Hessian. The torsion-free Hessian of the complex scalar F_z is symmetric in the two **real** slots (transpose, not adjoint); at coincident link keep the connection term in the left-invariant frame. Consequently
~~~
 Σ_{e,f} exp(2γ max(χ_z(e),χ_z(f))) ‖(∇²F_z)_{e,f}‖²₂
     ≤ C (h^−1+β h^−2) ‖df_z‖².                                    (1)
~~~
Use exp(2γ max)≤exp(2γχ_e)+exp(2γχ_f); the norms include both colors, ordered slots. No source-summed volume-free bound is asserted. The original T=t(r) or s=t(r₀)≤t with t(r)=c_p r²/(β R²log N); on every-strict-mass extended clock r≤a^−1/2, on selected/historical centered-average longer clock t≤C a^−4/3 β^(−6−15/48−2η)Lβ^−2. These are per-history statements first; the latter does not use any averaged generator. In particular γ⁻¹≤C(R+√(AT))≤N^(2/3) poly(β) on both calendars (joint P~√N improves the exponent). Thus (1) beyond N/9 beats every fixed volume/moment price. Estimates apply cofinally; no assertion at the pole, tuned mass or odd unapproved periods.

## 2. The actual H¹ Taylor jet and its curl

Fix one of R141's integer directions d, including 2e₁, (±1,±1,±1,±1), their proper-orbit rotations, or the finite axes/pair sums used for polarization. Use coordinatewise shortest lifts [z−x] with any deterministic translation-invariant convention at an even-N tie. Let I(k) embed an anchored vector u as V⁻½ exp(ik·x)τ_x u at x. Let w(ξ)=(H(ξd)+ζ)⁻¹v(ξd), or use R143's H_α with α=A (also valid at α=0). Let y_n=I(0)[ξⁿ] w(ξ). Define the alternate moment wave in full zero-character arrays by
~~~
 m(ξ)_e = V⁻½ Σ_z exp(iξ d·[z−x]) (dF_z)_e,    e=(x,i).
~~~
At genuine ξ=2πk/N the full forced array has coefficient V⁻½ Σ_z exp(iξ d·z)dF_z. Removing the character exp(iξ d·x) gives exactly m(ξ)=I(0)w(ξ); this is true for either penalty because the true scalar forced gradients are horizontal. Torus adjoint traces are translation equivariant even with all-AP fermions. No claim about an off-grid character on the torus.

For rough H¹ use the full array norm ‖u‖²+‖∇u‖², including all configuration derivative slots; I(0) preserves it with the anchored norm because translations are isometries. Both interpolants are holomorphic and polynomially bounded there on |ξ|≤ρ=c min(1/R,1/√(AT)) for sufficiently small fixed c depending on d,θ. For m this follows directly from (1), its gradient bound and ‖d‖₁|Im ξ|≤γ/2; summing V terms crudely costs a polynomial. For w, put q=1/T, K=H_α(0)+q; R142 §1 and R143 give the inverse as K^−½ times a bounded holomorphic inverse of the sandwiched form times K^−½v(ξd). For example the latter factor is bounded by C√(TD+R²D/A) irrespective of m. The left K^−½ is continuous into rough H¹ with norm ≤C(1+(1+β)/q)^½ by Weitzenböck and H_α(0)≥H₁(0). Hence this is holomorphy **in the specified H¹ space**, not just weak L² interpolation. On true nodes |k|≤b with b fixed, m−I(0)w vanishes. Interpolation of its degree-2b Taylor polynomial at 2b+1 such nodes recovers the n-th coefficient with weight O_(n,b)(Δ^−n), Δ=2π/N; Cauchy bounds the discarded tail there by poly(N) (bΔ/ρ)^(2b+1). Since Δ/ρ≤N^−1/3 poly(β), increase fixed b for any requested inverse power and n. Thus y_n equals [ξⁿ]m in rough H¹ up to sp, including both choices of α and the conjugate contour. Centering and contour ζ are never differentiated.

Write e=(x,i), f=(y,j), ℓ_ef=d·[x−y]. For exterior order e,f use (dy_n)_{e,f}=∇_e(y_n)_f−∇_f(y_n)_e. On χ_z(e),χ_z(f)<N/9 one has d·[z−y]=d·[z−x]+ℓ_ef (no period crossing). For each fixed n≥1 the binomial identity for the moment wave, and (1) on the complement, give the full L² array identity
~~~
 (dy_n)_{e,f} = Σ_{j'=1}^n (iℓ_ef)^{j'}/j'! (∇_f y_{n−j'})_e + sp.   (2)
~~~
Conventions: ∇_f y evaluated on slot e, no extra conjugation; per-pair RHS projected to an exterior array if tie signs matter, an sp change. At n=1, RHS is iℓ_ef (∇² F_Σ)_{e,f}, F_Σ=V⁻½Σ_z F_z. Polynomial factors ≤C_n N^n and any finite sum of up to V sources are harmless on the exponentially small tails and on H¹ jet errors. In particular the projection of dy_n to pairs of slots at the **same anchor**, including distinct colors on the same stored link, has norm sp. For that last observation alone the weighted estimate isn't necessary: on every genuine node the same-anchor curls of I(0)w vanish by the common anchor phase and exactness; interpolate their bounded H¹ wave as above. At n=0 closedness is exact. No sweeping claim of closedness for the n≥1 waves: off-anchor pairs remain.

## 3. The true site equation for the combined second-order source

Use metric-identified site generator fields X_b with unnormalized site-color basis, B*y=Σ_b y_b X_b♭ (here y on the site side), L=BB*. All y_n are gauge invariant by R145. Weighted δ commutes with gauge and δy_n is invariant, hence its gradient is horizontal. Cartan gives d(By_n)_b=−ι_(X_b)dy_n. For an arbitrary smooth site test z, not necessarily equivariant,
~~~
 ⟨dy_n,d(B*z)⟩ = Σ_b ⟨d(By_n)_b,dz_b⟩ + ⟨dy_n,Σ_b z_b dX_b♭⟩ .
~~~
The sign uses dz_b∧X_b♭=−X_b♭∧dz_b. The δ cross vanishes by horizontality of dδy_n. Derive on smooth configurations: at finite N all jets are smooth, since bounded perturbations are smooth translated multiplications and each fixed-order resolvent coefficient recursively solves an elliptic equation with smooth right side. From R145's **unprojected** fixed-z one-link formula, Σ_b z_b dX_b♭ is supported solely on two slots of the same stored link, and has pointwise norm ≤C|z| by fixed valence and the SU(2) bracket (C independent of V). Its pairing thus costs only sp ‖z‖, without paying dz. Write S_α=H₀(componentwise)+α L on site arrays. By density the actual strong L² site equation is
~~~
 ‖ B H_α(0)y_n − S_α B y_n ‖ ≤ sp,                                (3)
~~~
where H_α(0) here denotes its unanchored zero-character action. This is not an identity for an arbitrary neutral wave: the error is the metric pairing of its same-link curl with dX_b♭. In particular do not insert horizontal projectors before applying the same-link support assertion.

There is a true positive floor c_ad>0 for S_α on **equivariant site arrays** t_x(gU)=Ad_(g_x)t_x(U). Indeed for fixed x the scalar Laplacian Dirichlet form controls Σ_b ‖X_(x,b) t_x‖² ≤ C‖dt_x‖² pointwise using the norm of the orbit map. Differentiation of covariance gives X_(x,b)t_x=[b,t_x], so the summed squared commutator is a fixed positive multiple of |t_x|² by the spin-one SU(2) Casimir. Sum on x; both constants are volume free. Nonnegative αL adds no cost; the site operator is reducing on this equivariant space because scalar H₀ commutes with the isometric site action and L intertwines the combined site action. Thus ‖(S_α+ζ)⁻¹‖ on this space ≤C_θ/(c_ad+h), also for the conjugate-frequency row. Equivariance of By_n, B H_α y_n and the remainder follows from invariance on links and intertwining. Neither the constant scalar on the full site/test space nor a generic coexact neutral one-form is claimed gapped.

In the actual R142 selected-clock roster H=H_α(0), G=(H+ζ)⁻¹, J_j=[ξ^j]J_α(ξd), v_j=[ξ^j]v(ξd), w_j=[ξ^j]w(ξ). With zero-character identifications implicit, Y=J₂w₀+J₁w₁, w₂=G(v₂−Y). Therefore
~~~
 B w₂=(S_α+ζ)⁻¹ B(v₂−J₂ w₀−J₁ w₁) + sp/(c_ad+h).                   (4)
~~~
Same formula at order one with v₁−J₁w₀. This isolates the **actual vertical read of the entire forced intermediate wave** in the original or penalized quartic. There is no zero-energy pole from its own site resolvent; Y and the pieces of w₁ feeding it may still have them. One cannot infer the same formula for B G Y in isolation without B G v₂, replace an internal G by the site inverse in the full contraction, or discard high Schur/retardation terms. The actual selected anisotropic comparison remains Y(conjugate ζ)*G Y−w₁(conjugate ζ)*J₂ w₁ with diagonal-minus-off-diagonal strain at physical price 16a² in the R142 t−s contour. Same-link curl cancellation kills frozen gauge curvature in (3), not that quartic or its source-weighted basic/coexact part; no new AW/H3, mass-gap, matching, Spin(4), D10 or score result. Finite Lean and exact arithmetic below are kernel/algebra checks, not complete formalization of the analytic proof.

## 4. Physical improvement: the surviving high-divergence virtual response can be frozen, not deleted

First sharpen the site floor in the source-equivalent penalized representation α=A. Apply R144 low_horizontal144 (4) to the scalar |z| for an **arbitrary** fixed-frame site array; weak Kato gives |d|z||≤|dz| (approximate zeros by (|z|²+ε)¹ᐟ²). Combine the bad-set scalar form price with R144's good-configuration (5) for B*z:
~~~
 ‖z‖²≤C(β+ℓ²)‖B*z‖² + C/(βℓ⁴) ‖dz‖² + C(log N)² ℓ⁻⁸ ‖z‖² .
~~~
ℓ nearest integer to (A/β)^(1/6), so ℓ≍√β Lβ^(2/3), ℓ⁴≫log N and ℓ≪N. Absorb the last term; β+ℓ²≲ℓ². Since ℓ²/A≍1/(βℓ⁴), the **full** site operator S_A≥Γ_A with Γ_A≍β^(1/3) A^(2/3)≍β³ Lβ^(8/3) as a lower-bound scale (not a matched spectral asymptotic). This uses a fixed tiling on the full array, not a hard event on the anchored space. For bare α=0 take Γ₀=c_ad on equivariant arrays only; S₀⁻¹ below means this reducing-space inverse (not the full inverse through constants).

Fix ζ and the selected longer calendar, or center/compute the operator separately at every mass and average only the resulting prices. D_σ=L^†1_{[σ²,∞)}(L), Q_σ=B*D_σ B on unanchored links, equivalent in the zero fiber to 1_[σ,∞)(|V₀|), not the stochastic energy cutoff. In particular ‖B*D_σ‖≤σ⁻¹, including exact rank drops. Let C ω be the site array dual to the frozen-curvature map z↦Σ_b z_b dX_b♭, with ‖C‖≤C. For any smooth invariant wave u the proof of (3), *before* dropping anything, gives B H_α u=S_α Bu+C du. Hence
~~~
 B GY − S_α⁻¹ B Y = −S_α⁻¹ [ C dGv₂ − C dy₂ + ζ B GY ].              (5)
~~~
All substitutions are in the genuine zero character; here y₂ is w₂ unanchored. The crucial point is **not** to assume that dGv₂ or dGY vanishes on a single link. Instead ‖dGv₂‖≤C_θ h^−½ ‖v₂‖ by h₁≤h_α and positive sector spectral calculus, and ‖Cdy₂‖=sp by §2. Since B GY=B Gv₂−B w₂, R143's true-grid second Ward bound gives
~~~
 h ‖B GY‖ ≤ C( R²√D + B₁ + √M√h ) + h sp,
 ‖Y(barζ)‖ ≤ C ( A √M h^−½ + J_* B₁ h^−1 ),
~~~
where B₁=R√D+√A√M, M=M_m, J_* bounds ‖J₁‖. From the actual gauge/fermion split and order-one Bernstein, J_*≤C(β+R Lβ²+α). These are direct unprojected bounds. The reflected left row is Y(conjugate ζ)*; never use Y(ζ)* instead.

Therefore, in the actual selected fast-quartic roster, **at each comparison time separately**, one may substitute
~~~
 Y(conjugate ζ)* GY
 ↦ Y(conjugate ζ)* [(1−Q_σ) GY + B* D_σ S_α⁻¹ B Y]                 (6)
~~~
up to o(1) after physical scaling and contour integration. Keep the signed bare contact and both clocks as before. The order D_σ S_α⁻¹ is mandatory; no commuting spectral projections/elliptic inverses assumed. Formula (6) is a one-sided decomposition; its reflected left version is equally valid, or average the two, without double subtraction.

Indeed the pointwise absolute cost is bounded by C σ⁻¹ Γ_α⁻¹ ‖Y(barζ)‖ times
~~~
 (R²√D) h^−½ + (R²√D+B₁+√M√h) + (1+h) sp .
~~~
Under ∫_|Γ| |e^(Tζ)| |dζ|/h, each h^−p costs C_p T^p (also for positive powers of h by exponentially decaying rays, T≥1). After a², all terms through p=1 have positive powers of a, up to poly(β) times 1+M, on either calendar. The only dangerous term p=3/2 costs
~~~
 C σ⁻¹ Γ_α⁻¹ a² t^(3/2) J_* B₁ R²√D .
~~~
Use a² t^(3/2)≤C β^(−9−15/32−3η)Lβ^−3, R²√D≤Cβ⁴Lβ⁴, B₁≤Cβ²(Lβ³+Lβ²√M). Selected M≤Cβ^15/16 or its first moment obeys that bound after per-mass centering, use Jensen for √M. Bare J_*≤Cβ²Lβ³ and Γ₀=c_ad give allowable **σ=β⁻¹**; penalized J_*≤Cβ⁴Lβ⁴ and Γ_A≳β³Lβ^(8/3) give **σ=β⁻²**. The worst remainder is O(β^(−3η) polylog β)=o(1) in either case; η fixed strictly positive. Powers multiplying sp can be taken after choosing the desired exponent. The same argument handles each finite strain by real polarization of the jets/sums (or just use the original finite orbit directions). No need for a second moment of M.

R143 already paid the high-divergence *bare-curvature* U=J₂w₀ part of the bare virtual read at σ=β⁻¹, but could not delete the coupling of Z=J₁w₁. Here even the Z part in that read has a **static site inverse in place of dynamic internal output propagation** at the stated price; it has not been shown small. (The same component-wise bound holds with Y_L replaced by Z_L.) Formula (6) also retains the low-divergence virtual propagation, including neutral coexact/horizontal waves, and the original bare contact, and it does not rewrite the previously dressed high Schur blocks term by term. It is a physical-price subreduction of the original fourth response, not the required vanishing of its shear difference. No AW/H3 or route score change.

**Checks.** The isolated Python replay verified 10 immutable input blobs, 56,760 periodic phase triples (2,502 common-core cases; 14,190 failures of naive unwrapping), four exact interpolation stencils with alias counterguards, 24 noncommuting Gaussian-rational dynamical/static examples, wrong-order and reflected-row rejections, and the two clock exponents. Native Lean 4.36 with the project's pinned mathlib and strict warnings kernel-checks 11 finite mask/jet/curvature/static-site/scale statements, standard axioms only. In designing the matrix guard, identical real sources made an antisymmetric commutator invisible as a quadratic scalar; a complex source and the correct reflected-frequency dual make the wrong ordering distinguishable. These fixtures do not simulate an actual Wilson ensemble or constitute a Lean proof of the source-specific infinite-dimensional estimates. Independent native referee separately checked the mask Bernstein proof, exact form identity, gap balance, two-slot phases, ranked site replacement and both priced exponents.
