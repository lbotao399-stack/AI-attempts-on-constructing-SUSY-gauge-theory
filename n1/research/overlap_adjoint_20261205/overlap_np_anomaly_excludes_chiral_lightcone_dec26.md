# Nonzero current anomaly excludes a scalar massless-shell contribution (conditional physical theorem)

26 December 2026 UTC. Operator Li Botao; OpenAI Dot. Research-only, same original selected massless all-four-axis AP SU(2) adjoint-overlap physical e=0 representation. No claim of a full mass gap, numerical mass, beyond-one-loop coefficient, or grade. This strengthens the exact current-versus-anti-chiral scalar derivative identity using positivity of actual physical supercharges and *all* four symmetric current components.

Pinned inputs: Algebra blob 5d6e73239bb2937d3225e85794f27910c7446791 Theorems 3–4 Eq(33); cone blob d62c681a43badce702f3eccd0bf1cf00f0b3b70a Theorem3 Eq(28)–(30), common-domain smears; Generation 665ec8161370442f24ec4a74efc49f2925192fb7; #949 low source and #953 normalized current. Root companion overlap_np_anomaly_single_q_lift_dec26.md; earlier spectral curvature-square note uses a single state and is a different constraint. Inherited e=0 physical charge result, not inferred from #953 alone.

## 1. Momentum matrix and spectral Gram inequality

Let Q_i be the two physical undotted charges, a>0 their pinned coefficient, with Q_iΩ=Q_i^*Ω=0 and

    {Q_i,Q_j^*}=a P_{ij},       P=H I+Σ_k P_k σ_k≥0.

They commute with the joint translation spectral projections; see Cone Theorem 3(c). At momentum p=(E,⃗p) in the forward cone write P(p)=E I+⃗p·σ. Its eigenvalues λ_+=E+|⃗p|, λ_−=E−|⃗p|. Denote by Π(B) a joint spectral projection. Let D_{αdotβ}(p) be the symbol of the *Euclidean spinor derivative on positive-time field states* under the same OS identification. In Cone (29) Q_j^*=−Σ S_{jdotβ} bar Q_dotβ, with the constant invertible spin-reflection matrix S. From local anticommutator {q_i,bar q_dotβ}=a ∂_{idotβ} and the physical algebra it follows that

    P(p)=−D(p) S^T,             D(p)=−P(p) S^{-T}.             (1)

This equation fixes the relation between Euclidean derivative conventions and the Hermitian physical momentum matrix; no separate guess of Wick rotation or dotted epsilon. If S is unitary as in the pinned spin convention, S^{-T} is unitary. To avoid relying on a convention for normalization, write s0=σ_min(S^{-T})>0, then row-vector norm |(P S^{-T})_{β,*}|≥s0 |P_{β,*}|. Pure multiplication by a global unit phase does not affect the inequalities. Eq(1) can also be obtained from (29),(30) acting on the same smeared `barφ` and its derivatives (all in the old low multiplet).

Choose one real or complex smooth profile h supported strictly in positive Euclidean time, with fixed compact spacetime support. Set χ=[barφ(h)] and ψ_{βdotβ}=[J_{βdotββ}(h)] (no summation over β). These belong to the common domain, as do their Q variations; smeared derivatives create translation-generator vectors by the fixed sign in (1) on the states. For each of the four pairs β=+,- and dotβ=dot+,dot−, Algebra(33) gives

    Q_γ ψ_{βdotβ}=d_A ε_{γβ} D_{βdotβ}(H,P) χ,
    d_A=2 r_A a/3≠0,                                  (2)

where ε is the lower undotted alternating tensor. The other ε term vanishes since α=β. This uses J in the original fixed physical normalization; the equal-spin component has no antisymmetric gamma trace. There is no assertion about the full arbitrary operator algebra.

For χ and each ψ define positive finite scalar measures μ_χ(B)=||Π(B)χ||², μ_{βdotβ}(B)=||Π(B)ψ_{βdotβ}||². For a fixed ψ let the `q` Gram be M_{ij}(B)=⟨Q_jΠ(B)ψ,Q_iΠ(B)ψ⟩ (inner product conjugate-linear in first), and adjoint Gram N_{ij}(B)=⟨Q_i^*Π(B)ψ,Q_j^*Π(B)ψ⟩. Both are positive semidefinite, M+N=a∫_B P(p)dμ_ψ(p). The adjoint choice of index order is deliberate: with Q_iψ=c_iχ, M=c c† μ_χ, not its transpose. Use first bounded B and then monotone approximation; the profiles are in the energy domains and spectral commutation holds. Consequently, writing d_βdotβ(p)=D_{βdotβ}(p), e_β=(ε_{+β},ε_{−β})^T, the matrix-valued measure inequality is

    |d_A|² |d_βdotβ(p)|² e_β e_β† dμ_χ(p)
        ≤ a P(p) dμ_{βdotβ}(p)                             (3)

for every β,dotβ. This excludes any need for a single free-energy smearing or an assumed pointwise Wightman field. One may choose a scalar dominating measure μ_χ+Σ μ_ψ and take Radon–Nikodym densities: (3) then holds as PSD matrix inequality almost everywhere. Justification of PSD densities uses all constant vectors in a countable dense set and all measurable B. It follows also for a bounded measurable momentum-dependent test vector, not just for a fixed spin orientation; this avoids the uncountable-ray issue in a massless cone argument.

## 2. Exact absence of nonzero light-cone spectral mass for the anti-chiral bilinear

On every nonzero lightlike momentum p in the physical forward cone, P has rank one. Write P=λ_+ u_+u_+† with λ_+>0. At least one component (u_+)_β is nonzero. Since S^{-T} is invertible, some d_βdotβ in that row is nonzero. But e_β has zero β-component (because ε_{ββ}=0), and thus cannot lie in range(P) spanned by u_+ whose β-component is nonzero. Applying (3) to the null projection I−u_+u_+† shows the left density must vanish; d_A≠0 and d_βdotβ≠0 force dμ_χ=0 there. The choice of β,dotβ can be made measurably or, more simply, sum all four inequalities after applying the null projection. Thus

    Π({E=|⃗p|>0}) barφ(h)Ω=0                              (4)

for every such h. Reflect or use the conjugate equation to obtain the same statement for φ. At p=0 derivatives vanish, so there is deliberately no exclusion of a vacuum/zero-energy condensate projection.

This is a consequence of the exact nonzero current anomaly plus established physical supercharge positivity and translations. It rules out a massless one-particle delta shell (or any massless-shell weight of the local chiral scalar in this inherited representation). It does not rule out a gapless continuum with support arbitrarily close to the light cone, nor imply that the entire physical Hilbert space is gapped, nor a lower bound on condensates. No full Lorentz-invariant spectral decomposition or clustering is required beyond the pinned forward cone and spinor current Ward algebra. This is distinct from proving that an individual holomorphic q kills a ray of momenta: the full two-charge matrix and four current polarizations are crucial.

## 3. Quantitative suppression near the light cone

For p≠0 choose orthonormal eigenvectors u_± of P; measurable projections suffice at a degeneracy (choose any eigenbasis there). Test (3) on u_−. Sum β,dotβ. Since the two-spinor alternating matrix is unitary and antisymmetric, |u_−†e_β|²=|(u_+)_β|² (from the complementary spinor relation; overall phases cancel). By (1), Σ_dotβ|d_βdotβ|²≥s0² |P_{β,*}|²≥s0² λ_+² |(u_+)_β|². Thus

    |d_A|² s0² λ_+²/2 ·dμ_χ(p)
        ≤ a λ_− Σ_{β,dotβ} dμ_{βdotβ}(p),                 (5)

using Σβ |u_{+,β}|⁴≥1/2. This is again a measure/density inequality, valid at massive and lightlike momenta and not needing absolute continuity with respect to some preselected μ_ψ. The bound for λ_−=0 restates (4). Away from p=0 and light cone, equivalently

    ∫ λ_+²/λ_− dμ_χ ≤ (2a/(|d_A|²s0²)) Σ||ψ_{βdotβ}||²   (6)

with the integral over λ_−>0. In particular for any ε>0, δ≥0 take B={E≥ε, 0≤E²−|⃗p|²≤δ E²}. Because λ_−/λ_+²=(E²−|⃗p|²)/λ_+³ ≤δ/ε on B,

    μ_χ(B) ≤ [2a δ/(|d_A|²s0² ε)] Σ μ_ψ(B)
            ≤ [2a δ/(|d_A|²s0² ε)] Σ||ψ||².                (7)

The bound is linear fractional-invariant-mass suppression at fixed nonzero energy; no uniform lower bound on invariant mass is inferred. It gives a concrete numerical observable: compare positive spectral weights of low chiral bilinear and four current polarizations after thermal/time-spatial translated smearing. Exact result needs the physical continuum spectral calculus, not a finite-cutoff Ward algebra or gauge simulation. An approximate numerical test at finite regulator would need control of the associated limits.

This theorem shows an exact physical consequence of the quantum current anomaly that goes beyond the statement r≠0 itself, and is independent of whether the curvature-square κ receives higher-loop or NP corrections. No assumption of a nonzero condensate or its absence. It follows because the anomaly pairs complementary momentum derivatives with symmetric current components, incompatible with a rank-one supercharge anticommutator on a scalar lightlike excitation. Do not describe it as a mass gap proof or an exact numerical spectral threshold.


## 4. Descendants and anomaly scalars

Since Q_i, Q_i^* commute with Π(B) on the common energy domain, absence of nonzero null-shell spectral weight propagates from φ and barφ to Λ, barΛ, F, barF and their derivatives by (14),(16). In Algebra(18), the two chiral anomaly scalars mathsf X,bar{mathsf X} are proportional to these top components, and Θ_{μμ}=(mathsf X+bar{mathsf X})/2, ∂·R=(mathsf X−bar{mathsf X})/3. Thus these mean-subtracted trace/divergence fields also have no nonzero null-shell state component for positive-time smears. This does not constrain traceless stress or transverse current spectral weight, nor exclude a gapless continuum. It is an elementary consequence of spectral commutation and the exact old local multiplet, not a new mass-gap statement.


## 5. Conditional Källén–Lehmann consequence: infrared susceptibility integrability

The measure inequality (6) may be strengthened quantitatively if one uses the Lorentz-scalar two-point Källén–Lehmann representation for the same physical barφ state (requires the corresponding positive-energy Lorentz covariance/tempered physical two-point measure; do not infer it from a purely Euclidean finite hierarchy). Let dρ_sc(s) be its nonnegative invariant-mass spectral measure, s=m²≥0, excluding the vacuum atom at total four-momentum zero. With the pinned reflection phase the smeared state spectral weight is, up to fixed convention constants,

    dμ_χ(p)=|h̃(E,⃗p)|² dρ_sc(s) d³⃗p/(2E),  E=√(|⃗p|²+s),

where h̃ is the Laplace–Fourier transform of a smooth test function supported in positive Euclidean time. Eq(4) excludes a δ(s) massless-shell atom. Choose h(t,x)=h_t(t)h_x(x) with real nonnegative compact h_t supported t>0 and h_x a narrow nonzero spatial bump. On some compact momentum annulus p0≤|⃗p|≤p1 with p0>0 and 0<s≤s0 fixed, the magnitude |h̃| has a strictly positive lower bound: Fourier of a narrow bump is nonzero on the chosen bounded annulus by uniform continuity and phase control; the time Laplace transform is strictly positive and continuous on a compact positive energy interval. On this set λ_+²/λ_−=λ_+³/s≥(2p0)³/s and E is bounded above. Thus (6) and the positive annulus volume yield

    ∫_{(0,s0]} (1/s) dρ_sc(s) < ∞.                           (8)

A nonzero spectral continuum may still reach s=0; its scalar susceptibility is nevertheless infrared integrable (the unrenormalized total zero-momentum susceptibility can have ultraviolet divergences and a vacuum-disconnected term). This is a conditional sharp infrared bound, not a mass gap or numerical mass. At the level of the IR contribution to the Euclidean connected point kernel, use Δ_s(r)=√s K_1(r√s)/(4π² r) for s>0. Then r⁴Δ_s(r)=(1/s)[(r√s)^3 K_1(r√s)/(4π²)], where the bracket is bounded for all positive argument, tends to zero at infinity, and also tends to zero at zero. Dominated convergence against dρ_sc(s)/s on (0,s0] gives r⁴ C_IR(r)→0 as r→∞. With ordinary polynomial spectral growth, the separated high-mass part is exponentially suppressed as r grows, so connected scalar correlation is o(r^-4); without that additional growth input retain the explicit IR-only statement. The possible vacuum-condensate projection has been excluded from the connected nonzero-momentum spectrum here. This corollary concerns the selected matched Lorentz-scalar channel and requires no numerical condensate or mass determination.

Independent same-family reviewers accepted (1)–(7), with actual Cone (5), Proposition 1(b), Theorem 3(a,c,d) supplying D=−Ht4−iPk tk and t4 S^T=I, σk=i tk S^T. In particular Q_i(1+H)^−1/2 is bounded and commutes with translations, which rigorously gives joint spectral projection commutation on D(H^1/2). The rank-one matrix test and orientation of M,N checked exactly. The Källén–Lehmann consequence (8) was independently derived from the already pinned old Generation Lorentz covariance when that sector is used; in particular ρ_sc((0,ε])/ε≤∫_(0,ε]dρ_sc/s→0. The free limit has continuous two-particle scalar spectrum, so no contradiction; there is no uniform-in-coupling claim on constants. A marginal improvement in (5) replaces λ_+²/2 by (λ_+²+λ_−²)/2 via the exact complementary-eigenvector row norms; the weaker (5) suffices. No external model-family audit yet.

Additional exact finite checker check_overlap_np_anomaly_spectral_dec26.py: 19,898 Gaussian-rational comparisons PASS, including 11,898 rank-one and null-space tests and 8,000 near-cone Gram tests with exact rational orthonormal spinors. It verifies the component projection and stronger λ_+²/2 bound algebra, not the closed-domain/spectral analytic assumptions.
