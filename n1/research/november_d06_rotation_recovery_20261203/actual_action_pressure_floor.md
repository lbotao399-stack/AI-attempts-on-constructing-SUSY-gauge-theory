# R92 addendum. A pressure floor for the original Wilson action channel and cancellation in its mass response

Human operator Renko6626; native Dot Astra r92_pressures, independent of the separate R92 weighted-Green improvement. Input PR #303 `b5b294fc6074e01c5488944eef751e0d09d18145`. No Codex. This is not an obstruction to D06/H3: all estimates below allow contact fluctuations; no separated physical kernel is bounded below.

Use the same finite torus, strictly interior mass/stiffness rectangle (ℓ=log N, β=λℓ, m=−u/ℓ), original signed all-AP vacuum ω, and actual positive compressed gauge law μ=μ_r as in the companion action-pressure proof. Averages over parameters are normalized Lebesgue averages; center first at each parameter. At every allowed parameter separately, the following variance result holds (in particular it does not require a fixed-pair subsequence).

## 1. One-link lower Dirichlet energy on the positive law

With fundamental left-shift generator T_a=−iσ_a/2 orthonormal in the product bi-invariant SU(2) metric, write X_e for the three-vector of link derivatives, I_p=1−c_p the Wilson deficit and E=Σ_p I_p. On a single link belonging to p, exactly
```
Δ_e I_p=(3/4)c_p,       |X_e I_p|²=(1−c_p²)/4≤I_p/2.
```
Transport to the base or reverse orientation only rotates the three-color vector. Each e meets six plaquettes. R84 [center_quotient_covariant_transport.md](center_quotient_covariant_transport.md) (1) gives sup_p μ I_p^j ≤ C_j β^-j for fixed j; R83 [source_gradient_star_fisher.md](source_gradient_star_fisher.md) (2) gives sup_e μ|X_e F_r|²≤C in the same measure. Smooth compact Haar integration by parts in the three directions at e, for log density −βE+F_r, now gives
```
β μ|X_e E|² = μΔ_e E + μ⟨X_e F_r,X_e E⟩.
```
Pointwise |X_e E|²≤3Σ_{p∋e} I_p. Thus the cross term is O(β^-1/2), whereas μΔ_e E=9/2+O(β^-1). In fact β μ|X_e E|²=9/2+O(β^-1/2) uniformly in the link and parameters. In particular
```
μ|∇E|² ≳ V/β,                 sup_e μ|X_e E|⁴≤C/β².            (9)
```
No gauge-fixed action direction, fieldwise invertibility, or fermion determinant sign assumption entered this Haar identity.

## 2. Weighted Bochner and the nonlocal second massless-hop trace

Let L=Δ+⟨∇(−βE+F_r),∇·⟩, the *reversible differential operator* on the compact product gauge group; it is used only in a variational inequality, not as a transfer/mixing assertion. For a real gauge observable A, write ξ=∇A. With all expectations in μ,
```
μ LA=0,   μ[(A−μA)LA]=−μ|ξ|²,
Var(A) μ[(LA)²] ≥ (μ|ξ|²)²,
μ[(LA)²]=μ[||Hess A||²_HS+(Ric+β Hess E−Hess F_r)(ξ,ξ)].      (10)
```
The last identity is integrated Bochner: apply ½L to |∇A|², integrate with μ, then integrate ⟨∇A,∇LA⟩ by parts. Hess is Riemannian, not the ordered derivative matrix; second variation at U in ξ is the second derivative along t↦(exp(t ξ_e)U_e)_e with ξ_e **frozen at that field**, not differentiating the vector field. In contraction the antisymmetric connection term vanishes. Product Ricci has uniformly bounded operator norm (not an extra volume factor). Below start with A=E; all estimates also hold uniformly for A=Σ_p w_p I_p with deterministic real |w_p|≤1. Indeed E and A have finite-incidence Hessians (each plaquette reads 4 links), bounded entries in unit directions, and uniform Schur operator norm. Thus ||Hess A||²_HS≤CV and the first, Ricci and gauge terms of (10) cost at most CV since μΣ_e |ξ_e|²≤CV/β. The same local plaquette bound gives
```
|ξ_e|≤C,    μ[V^-1Σ_e |ξ_e|⁴]≤Cβ^-2.                         (11)
```

It is essential to estimate Hess F_r on the **same random ξ**, not to substitute the R82 mean Hessian applied to a deterministic profile. R82 [annealed_force_weak_collar.md](annealed_force_weak_collar.md), (1)–(4), compares all ordered link jets up to order 2 on the original common no-mark good event Γ with those of the true oriented log Pfaffian. Each entry error is superpolynomial in N, even after any fixed polynomial in V loss. μ(Γᶜ) is superpolynomial and on all fields the compressed fixed-link second derivatives are poly(β), so the O(V²) contraction times (11)'s pointwise bound is harmless off Γ. This is the native comparison at `critical_mass_subpole_signed_chessboard.md`, owner commit 548321c0d44bf166c895ad11d69bf25978425a54, blob f2f17d338387bba7ef075c905fcffe116fae9151. No off-Γ division by a Pfaffian and no differentiation of Γ or its alarm.

On Γ let D be the original Wilson operator, G=D^-1=(D+H_alarm)^-1 there. Directional primes below are along the frozen geodesic:
```
Hess F_r(ξ,ξ)=½ Re Tr[G D'' − G D' G D'] + sp.                (12)
```
The positive oriented Pfaffian on Γ squares to the determinant; this is the second log derivative, not a positivity inequality for it. D is the on-site constant plus independent nearest-link hopping terms, in the adjoint and actual AP seam. Each directed endpoint block D'_{vw} coming from e={v,w} is bounded by C|ξ_e|, each D''_{vw} by C|ξ_e|²; there are no two-distinct-link D'' terms and at most fixedly many edges per column. Native B2 of [subpole_bare_scalar_angles.md](subpole_bare_scalar_angles.md) bounds all fixed-endpoint blocks of the lift G by C. Hence |Tr GD''|≤C Σ_e |ξ_e|² on Γ.

For the quadratic trace use |Tr[(GD')²]|≤||GD'||²_HS. If P_v is the spin-color site projection, set h_v=tr(P_v G†G P_v), h_e=h_v+h_w. Expand GD' one block-column at a time. In column w, each adjacent v term G P_v D'_{vw} has squared Hilbert–Schmidt norm ≤C h_v |ξ_e|². Cauchy–Schwarz on the bounded number of terms gives
```
||GD'||²_HS ≤ C Σ_e |ξ_e|² h_e,
Σ_e h_e² ≤ C Σ_v tr[P_v(G†G)²P_v] = C Tr[(G†G)²].            (13)
```
For the second inequality apply HS Cauchy on the rank-12 site block, and ||P_v G†G P_v||²_HS≤||G†G P_v||²_HS before summing. B3 and the gapped native lift give on Γ
```
V^-1 Tr[(G†G)²]≤C(β²+β⁴/V).
```
Indeed count singular values in shells at s≥c/β by C(1+Vs²), divide by s⁴ before summing. This is a fieldwise fourth inverse moment on Γ, not an unlifted assertion elsewhere. By Cauchy–Schwarz over μ and the edge counting measure together, (11) and (13) imply
```
V^-1 μ[1_Γ ||GD'||²_HS] ≤ C (β^-2)^1/2 (β²+β⁴/V)^1/2 ≤ C.    (14)
```
It follows that μ|Hess F_r(ξ,ξ)|≤CV. This controls the actual trace cost even though a pointwise inverse-operator norm estimate would lose two powers in the trace derivative. Equations (9)–(14) imply at every allowed strict parameter
```
Var_μ(E)/V = Ĉ_{ss}(0) ≥ c/β².                                (15)
```
Here e_s is the companion site-centered cube average, Σ_x e_s=E. Since |α|=|8c_r|≥c β on the rectangle by R91, the reconstructed centered energy Y=α(e_s−μe_s) has Ĉ_YY(0)≥c>0 at every parameter, while the companion pressure argument gives the matching O(1) **upper in β average**. A pointwise upper is not claimed.

**Small-momentum strengthening.** The same lower test applies to A_f=Σ_x f(x)e_s(x), f(x)=cos(k·x), for every periodic momentum |k|≤k_* with k_*>0 an N-independent small constant. In this sum each original plaquette coefficient w_p(f) is a finite convex combination of f at sites a bounded lattice distance from any link base x_e of p (the coefficient for f=1 is exactly one). Thus |w_p−f(x_e)|≤C|k| and
```
|X_e A_f − f(x_e) X_e E|² ≤ C|k|² Σ_{p∋e} I_p .
```
Use |z+w|²≥½|z|²−|w|², (9) linkwise, μΣ I_p≤CV/β, and Σ_x cos²(k·x)≥V/2. One obtains μ|∇A_f|²≥(c−C|k|²)V/β. The upper μ(LA_f)²≤CV already proved for all |w_p|≤1; (10) and translation invariance now yield Ĉ_ss(k)≥c/β² also in this small ball, since Var A_f≤V Ĉ_ss(k). Consequently Ĉ_YY(k)≥c there. A spatially local contact component is perfectly compatible with such a plateau. No nonzero-momentum statement about the sign or cancellation of the mixed mass-energy covariance follows.

## 3. Original mixed stiffness/mass derivative; no differentiation of a compression

Use the original partition p=V^-1 log ∫dU exp(−βE) Pf(CD_m) and q_A=∂_m p. With u,N fixed, ∂_β differentiates at **constant mass**. The mixed derivative reads the connected signed insertion of the uniform independent mass derivative and the gauge energy, divided by −V; there is no seagull since E is independent of m and Pf(CD_m) independent of β. This insertion is an undivided Pfaffian minor with the bounded gauge spectator, not an inverse times a signed probability on bad fields. On Γ the original site derivative is the ordinary log mark; outside Γ the native undivided degree-two comass bound controls it with O(poly(β)e^(−cβ²)) even with a single bounded plaquette. The R78/R83 fixed-site derivative comparison to q_r on Γ and the all-field polynomial bound on q_r restore the actual μ connected read; all means included; Σ over relative displacement incurs only V times a superpolynomial error. Hence exactly up to sp,
```
Ĉ_{q e_s}(0)=− ∂_β q_A+sp.                                    (16)
```
The β derivative on the right is not applied to μ, r,d, or q_r. In particular this mixed derivative is not the second mass derivative and needs no fermionic loop/contact subtraction.

B1–B4 of [subpole_bare_scalar_angles.md](subpole_bare_scalar_angles.md), also used for q_A in [mass_selected_variance.md](mass_selected_variance.md), give q_A(λℓ,−u/ℓ)=s_{N,δ}+O(ℓ^-1/16) throughout the compact rectangle. Importantly one may choose the **same** δ=ℓ^-1/16 and radius ceil(ℓ^5/64) at both ends: B3 costs O(δ+β/V), B4 costs O[δ^-2(r⁴/√β+β^-1+exp(−cδr))], both O(ℓ^-1/16), uniformly for λ bounded above and below. The deterministic s_{N,δ} uses periodic massless identity links, hence is independent of β and m at fixed N,δ. No stronger R92 input is used. From (16), uniformly in u,
```
|average_λ Ĉ_{q e_s}(0)| ≤ C ℓ^-17/16.                         (17)
```
This is the absolute value **after** signed parameter averaging. It does not control average_λ |Ĉ_{q e_s}|.

To restore actual α=8c_r let α_0=8/(12π²m) at fixed u, independent of λ and O(ℓ). The residual coefficient satisfies |α−α_0|≤C log ℓ by the R91 Wilson–Majorana threshold. The companion pressure and preexisting mass average imply average_(λ,u) M_s=O(ℓ^-2), average_(λ,u) M_q=O(ℓ^15/16). Fourier covariance positivity under μ and parameter Cauchy–Schwarz give average_(λ,u)|Ĉ_{q e_s}(0)|≤Cℓ^-17/32. On the rectangle, denoting parameter average by an overbar,
```
|overline[Ĉ_{qY}(0)]|
 ≤ C [ℓ^-1/16 + (log ℓ) ℓ^-17/32] = o(1).                     (18)
```
There is no sign assumption inside the average and no cancellation asserted pointwise in λ. With R=δ(q_r−αe_s) the actual centered remainder, (15),(18) prove
```
overline[Ĉ_{RY}(0)] = overline[Ĉ_{qY}(0)]−overline[Ĉ_{YY}(0)] ≤ −c+o(1),
overline[Ĉ_{RR}(0)−Ĉ_{qq}(0)] = overline[Ĉ_{YY}(0)−2Ĉ_{qY}(0)] ≥ c−o(1). (19)
```
Thus the prescribed cancellation of the leading flat curvature jet **increases**, rather than decreases, the parameter-averaged full zero-momentum susceptibility by at least a fixed positive amount. It is not an L²-orthogonal removal from the actual mass mark. No claim about which piece of that variance is contact versus separated, about fixed mass/stiffness cancellation, about the signed fermionic two-insertion diagonal contact, or about a physical angular counterexample. These are new restrictions on interpreting this particular flat compensation, not a new G obstruction or D06 milestone.

## 4. Single-site consequence without parameter averaging

For every N large a constant fraction of all N⁴ lattice momenta are in the fixed small ball of §2 (zero Nyquist ambiguity there). Normalized Fourier inversion at zero separation and positivity in μ give Var(Y_x)=V^-1 Σ_k Ĉ_YY(k)≥c. Conversely e_s is a positive finite average of fixed deficits with total weight six, so R84 and |α|≤Cβ give Var(Y_x)≤C. For the original mass mark, even without the new Green estimate, the proof of native B1 explicitly gives V^-1Σ_x E_lift |½ tr G_xx−s_{N,δ}|=O(β^-1/16), with both scalar traces uniformly bounded by B2 and the free Fourier sum. Thus the averaged **squared** error has the same bound. On the common good field the P4 and all-AP lifted local inverse blocks agree to sp after moving the seam far from x (the gapped B2 resolvent identity across that seam); on the bad all-field lift B2 still bounds the mark, and only the bounded compressed q_r is read in μ. Equivalently use the contractible R78/R83 point mark and positive-gauge-spectator/comass comparison for both seams. The translated μ is exactly homogeneous so the spatial mean bound transfers to each μ variance, Var(q_{r,x})=O(β^-1/16). Positive-law Cauchy–Schwarz thus gives |Cov(q_{r,x},Y_x)|=O(β^-1/32)=o(1). In particular for each allowed strict parameter and site
```
Cov(R_x,Y_x)=Cov(q_{r,x},Y_x)−Var(Y_x)≤−c,
Var(R_x)−Var(q_{r,x})=Var(Y_x)−2Cov(q_{r,x},Y_x)≥c
```
for all sufficiently large N. If one also uses the independently reviewed stronger R92 weighted-Green estimate Var(q_{r,x})=O(β^-1 log²β), the Cauchy–Schwarz error improves to O(β^-1/2 logβ); this refinement is not needed for the sign. Unlike (19), this is a strictly **single-site** gauge-mark covariance, not the two-fermion signed Berezin contact or a lower bound at physical separation.
