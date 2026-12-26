# Integrated physical stress and translation generators on the local current-multiplet domain

26 December 2026 UTC. Human operator Li Botao. Corollary of reviewed Claude Opus 5.6 proofs, derived by OpenAI Dot GPT-6 /root/883_charge and independently rederived by /root/883_cone. Same selected interacting massless adjoint-overlap four-axis AP functional, periodic links, fitted trajectory, almost-every reference coupling in I′, cutoff/volume subsequences with e=0 as in the pinned inputs. The following input blobs are verified on actual main 2ceab7367bc3dd79ec7c26d7ad9fa9b5a3629250:
- `overlap_supercharge_algebra_dec25.md` 5d6e73239bb2937d3225e85794f27910c7446791
- `overlap_charge_limits_dec26.md` 1674ccac109997ba31e4f3eac881633488875086
- `overlap_rotations_dec26.md` 85f13a2f3805d247d5966581607b14f31523f1a6
- `overlap_vacuum_energy_sign_dec25.md` 34a5280c8dd0e809cd45a65cf7f89ff23acee80f
- `overlap_trace_action_dec26.md` 284a9a4bed0cebab61dec2d7a4937ac08386d964
- `overlap_vacuum_energy_zero_dec26.md` d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a
- `overlap_forward_cone_dec26.md` d62c681a43badce702f3eccd0bf1cf00f0b3b70a
- `overlap_norm_charges_dec26.md` 1e98715c10fbfb5ad50f63ccba0405e9e37b9994
- `overlap_generation_dec26.md` 665ec8161370442f24ec4a74efc49f2925192fb7
- `overlap_locality_dec26.md` 82b280a78353f3609c0a2977cbd866b9208d911b

## 1. Exact mixed local bracket

Use #872 equation (17), #890 equation (14), the local Ward identity and #883 Proposition 1(b), Theorem 3 (28)–(30) on the same representation. Work on the dense invariant current-multiplet local polynomial D_loc^M, with energy graph core for every H^k, and H_M=H_F for the enumerated fields through dimension four by #901. All finite spacetime smears have the fixed compact time support and smooth functions of #902; use its normalized complex η_R with p≥4, χ_R(x)=χ(x/R), h_R(t,x)=η_R(t)χ_R(x). No fixed smearing or spatially simultaneous actual adjoints are assumed. Let J_R=J_4(h_R) and bar J_R=bar J_4(h_R). Global charge symbols Q and bar Q are exactly those of #883.

On D_loc^M the sum of the two graded local actions is
```
B_(α dotβ,R) = {bar Q_dotβ, J_(4α)(h_R)} + {Q_α, bar J_(4dotβ)(h_R)}
             = 2a Σ_ν t^ν_(α dotβ) [Θ^E_(4ν)(h_R) + (ς/4) C3^E_(4ν)(h_R)].    (1)
```
In (17) the C1 terms are opposite and cancel, the C3 terms have the same sign. Equation (23)'s possible identity contribution is m/a, with actual e=−m/a=0 by #882 Theorem 1 and Corollary 1(a), not by a choice of H shift. The local Ward equalities are operator relations on the common local domain from #890/#893. Both chiral smears use the same h_R; (1) does not identify them with finite-radius Hilbert adjoints.

#902 Theorem 1(9) gives J_R ψ→Qψ and bar J_R ψ→bar Qψ in the graph norms of all H^k for fixed ψ∈D_loc^M; global Q,bar Q preserve that domain and are bounded by the H^(1/2) graph norm. Thus each order in (1) converges: the global operator on the localized error is controlled by the H^(k+1/2) estimate, and the localized operator on the fixed globally transformed vector has the same strong limit. No equal-radius two-localized-product operation is used. The limit is
```
B_(α dotβ,R) ψ → 2 {Q_α,bar Q_dotβ} ψ
             = −2a [t^4 H + i Σ_k t^k P_k]_(α dotβ) ψ.                     (2)
```
The t^ν are four independent spin matrices. Right multiplication by S^T uses t^4 S^T=I and t^k S^T=−iσ_k. Taking trace divided by 4a isolates Θ^E_44 because C3_44=0. Taking tr(σ_k B_R S^T)/(−4ia) isolates Θ^E_4k+(ς/4)C3^E_4k. Equations (1),(2) prove, for every k-energy graph norm,
```
Θ^E_44(h_R) ψ → −Hψ,
[Θ^E_4j(h_R)+(ς/4)C3^E_4j(h_R)] ψ → −iP_j ψ.                           (3)
```
This sign is precisely the reflected Euclidean convention of the pinned cone result, not a change of physical energy normalization.

## 2. The spatial curl is a vanishing boundary operator

For each spatial component C3^E_4j is a finite linear combination of ε_(4jil)∂_i R_l. Let μ_l be the positive vacuum spectral measure of the continued current component R_l, using the genuine Hilbert norm. Translation positivity, the forward cone E≥|p|, and the tempered Wightman distribution for R_l (#890/#893 and the local reconstructed representation) imply a locally finite positive measure on the cone with polynomial mass growth (Bochner–Schwartz); no low-mass power law is needed. The derivative gives a factor p_i, removing any zero-momentum atom contribution. Each vacuum energy graph norm squared equals, up to the fixed Fourier normalization,
```
R^6 ∫ (1+E)^(2k) |p_i|² |χ̂(Rp)|² |η̂_R(E)|² dμ_l(E,p).
```
Split E≤R^(−p) and E≥R^(−p), where the exponent p≥4 is the parameter in #902, not the spatial momentum vector. In the first region |p_i|≤E≤R^(−p), |η̂_R(E)|≤C, χ̂ bounded, μ_l(E≤1) finite by the cone. This is ≤ C_k R^(6−2p). In the second region the filter bound |η̂_R(E)|≤2R^(−p)|ĝ(E)|, for a fixed Schwartz ĝ, and |p_i|≤E give exactly the same bound, since polynomial spectral growth makes the remaining weighted Schwartz integral finite. Thus this vacuum graph norm tends to zero in all k, even with a massless atom.

By distributional integration by parts, (∂_i R_l)(h_R)=−R_l(η_R⊗∂_iχ_R). The spatial derivative of a plateau is supported in a far annulus; the time support stays fixed, so for any fixed compact current-multiplet local polynomial A the smear is spacelike separated once R is large. Graded locality (the current R is even) gives D_R AΩ=A D_R Ω. The energy bounds for the fixed A extend vacuum decay to every H^k graph norm of AΩ. Summing the finite curl coefficients proves C3^E_4j(h_R)→0 strongly on D_loc^M, in all such graph norms.

## 3. Consequence and precise scope

Combining (3) with the boundary result gives actual strong integrated tensor limits
```
Θ^E_44(h_R) ψ → −Hψ,      Θ^E_4j(h_R) ψ → −iP_jψ,      ψ∈D_loc^M.
```
The limits are the physical reconstructed generators in the fixed stress normalization; closure on this core gives H and P (D_loc^M is an H graph core, |P|≤H, and heat smoothing approximates a P-domain vector). The local contact coefficient a>0 is the same as the mixed algebra; the convention Q_ph=√(2/a)Q gives physical coefficient 2 with the corresponding opposite chirality, leaving the stress identity unchanged. The identity subtraction is not a free arbitrary constant: the local Ward number m/a is fixed and vanishes by #882; an added nonzero identity would change the bracket or yield an R³ divergent spatial integral.

This proves the generator identification of the particular centered conserved renormalized stress tensor on the selected actual current-multiplet graph core. It does not prove actual adjoint convergence of complex finite-radius stress or charge smears, real smearing, arbitrary local fields beyond the selected enumerated domain, the complete coincident translation Ward prescription, all physical source sectors, equivalence to the time-only spin regulator or an unrestricted lattice metric-variation identity. The trace-action packet #881 remains fixed-box in that respect. E14.2/F08 and all remaining criteria retained; no grading decision.
