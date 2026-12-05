# True exterior Pf score: double-root differences and GW influence sum

This directly addresses the remaining conditional-mean score Cov_phys(F,E_a L_a) of OVERLAP_ONE_PATCH_PHYSICAL_PF_SCORE_COVARIANCE.md. The local influence estimates use actual physical one-copy D_m, original AP, Wβ, and normalized endpoint conditional densities. A global source covariance is not proved: identify separately the good chart conditions and propagation from actual Gibbs influences to the needed signed source covariance.

## 1. Exact Ginsparg–Wilson budget for the physical rooted resolvent

Let D=(I+V)/2 with the native unitary polar V, and D_m=m+(1−m)D. The exact identities Re D=D†D and D_m†D_m=m²+(1−m²)D†D imply
  Re D_m=(D_m†D_m+mI)/(1+m).
For m>0 and G=D_m^−1 this yields the exact real Ward budget
  m G†G=(1+m) Re G−I.
Normality gives the same for GG†. C in M=C D_m is local unitary and commutes with scalar real localization weights, so all squared cross Hilbert–Schmidt norms below are the corresponding physical ones for M^−1 (up to this exact unitary action).

For any positive scalar weights W_e supported/decaying around link e with Σ_e W_e²≤C I, and true spatial-time patch weight W_a,
  Σ_e ||W_e G W_a||_HS² ≤ C/m Tr W_a[(1+m)Re G−I]W_a.
The same holds with directions exchanged. If cut s and patch a run over all cuts and uniformly overlapped exponential time/spatial channels, then Σ_{s,a} W_{s,a}²≤C I, since at any site the temporal distance from s or its opposite plane varies with s. Therefore for fixed true link e,
  (1/N)Σ_{s,a} ||W_{s,a}G W_e||_HS² ≤ C/(mN) Tr W_e[(1+m)Re G−I]W_e.
One may use only J comparable to εN selected cuts at a cost 1/ε. These are true positive physical inequalities, not a global m^-2 inverse replacement. At m≈μ/N only a dimensionless actual rooted Re G trace remains. This trace may diverge at local physical low modes; no bound follows from the donor kernel gap, and no m=0 inference is made by dividing by m.

## 2. Actual single exterior-link change

Let U,U′ differ only at one true exterior pivot link e. All endpoints admitted; write h for the operator chord distance of this one change. Let x denote the inner patch pivots, ranging over a common fixed convex chart where both endpoints and their conditional densities have the verified assumptions of the one-patch note (most notably β-strong convexity, compressed R_a, and chart diameter times R_a bounded). No gauge interpolation of U to U′ is required.

For these two actual endpoints, M′−M=W_e B_e W_e with ||B_e||≤C h, from the exact two-endpoint donor resolvent identity (finite-hop Wilson donor difference at e), with W_e weaker than the exponential donor propagation. For a genuine independent inner derivative M_i, M_i′−M_i has weighted trace norm ≤C_a h exp(−c d(a,e)), since differentiation brings an insertion supported at a, and the difference is expanded by replacing true endpoint resolvents one at a time with the e-localized resolvent identity. Donor derivatives with respect to true disjoint links do not change between endpoints; if the chosen patches overlap/gauge-fixed coordinates share marked links this is included in the near exponential term. No interpolation through hard collar is used.

For L_a=1/2Tr(M^−1 Δ_a) and Δ_a=W_a H_a W_a, write κ_a as an upper bound on ||H_a|| (trace norm is used for local Hölder changes). For spatially compressed square-root Gram channels, Δ_a′−Δ_a weighted trace norm ≤C_a h^1/2 exp(−c d(a,e)); derive via the true donor two-endpoint locality into the patch, square-root Hölder and genuine anchor changes (when a path touches e it is a near term). Other versions of Δ_a must verify this support property. Then for T_ae(U)=||W_a M(U)^−1 W_e||_HS and T_ea(U)=||W_e M(U)^−1 W_a||_HS, exact trace/resolvent identity gives
  |L_a(U′)−L_a(U)| ≤ C_a [h^1/2 e^−cd R_a + κ_a h T_ae(U′)T_ea(U)].
Indeed the first term changes Δ_a explicitly; the second is Tr[M′^−1(M′−M)M^−1 Δ_a] with roots at a and e. No linearization is used.

Differentiating the actual endpoint conditional log-density ratio ell(x)=log p′(x)−log p(x), normalizing constants irrelevant, gives
  |∂_i ell| ≤ C_a h[(β+1) 1_{shared plaquette} + e^−cd R_a + T_ae(U′)T_ea(U)].
The true conditional Haar Jacobian cancels (same chart). Original Wilson and cutoff derivatives appear only when e and inner pivot share a plaquette, and the cutoff C² derivatives are bounded on the strictly inner chart. The actual Pf derivative follows from
  ∂_i ell_Pf=(1/2)Tr[(M′^−1−M^−1)M_i + M′^−1(M_i′−M_i)].
This retains the entire original Pf score and shared-plaquette contacts. By the exact one-patch resolvent identity, T_ae and T_ea at different inner x are comparable to their values at any fixed chart root (with factor 1+C_a r R_a), in each true exterior endpoint; this uses one local compressed inverse and never an off-diagonal inverse smallness assumption.

## 3. Conditional mean difference and actual heat-bath influence sum

Define the bridge of normalized scalar densities on the same chart by p_τ proportional to p^(1−τ) p′^τ. This is not a gauge-field interpolation. Its negative log Hessian is the weighted average of the two actually verified endpoint Hessians, hence ≥cβ on the common convex chart. The exact conditional mean difference is
  E_{p′} L_a′−E_p L_a = E_{p′}(L_a′−L_a)+∫_0^1 Cov_{p_τ}(L_a,ell)dτ.
Earlier local Hölder of L_a is C_a[R_a |x−y|^1/2 + R_a²|x−y|]; using independent pairs in the bridge and E|X−Y|²≤C/β gives a β^-3/4 R_a+β^-1 R_a² factor times the above ell-Lipschitz bound. Chart-root comparisons apply to all tau. So the complete exterior *conditional mean* difference obeys, with chart constants,
  |E_{p′}L_a′−E_p L_a|
  ≤ C_a [h^1/2 e^−cd R_a + κ_a h T_ae′ T_ea
    + (β^−3/4 R_a+β^−1 R_a²) h ((β+1)1_shared + e^−cd R_a + T_ae′ T_ea)].
All RHS cross propagators may be taken at any common-chart representative for each actual endpoint, with fixed factors. This is distinct from the direct physical Wick derivative and from the conditionally centered score.

One can pressure-test summation under a bona fide original one-link heat-bath law: sample U from actual normalized physical law and U′ by its actual conditional given every link except e. Both marginals are exactly original, without any projected Gaussian replacement; h≤2. Restrict to endpoints with the same good chart containing the actual patch pivot coordinates, and use chart comparison to choose T_a e at U,U′ themselves. On that good endpoint event |T_ae′ T_ea|≤(T_ae′²+T_ea²)/2. Sum all patches a over all cut positions and divide by N; use §1 on the true endpoint laws to bound the cross terms by
    C/(mN) E_phys Tr W_e[(1+m)Re G−I]W_e.
Indicator restriction only decreases this positive bound. The direct exponential and shared-plaquette parts satisfy an O(1/N) geometric support sum at fixed e, times the displayed β and R factors. Thus there is a real weighted exterior influence budget, not a fictitious independence of conditionally centered local scores and not an m^-2 whole inverse norm. At uniform R_a and actual bounded expected local trace, it gives an O(κ+β^−3/4)+O(β^1/4/N) bound on expected per-link change of the averaged good exterior score; for εN cuts multiply by O(1/ε). Small κ on physical good channels needs its own localized comparison. Even when this total per-link influence is small, a signed source covariance may accumulate over volume. The exact filtration weighted criterion in the previous note (or a new source-relative covariance/Dirichlet theorem) is still necessary. No use of cut averaging for score covariance without that further estimate.

## Limits

Uniform good charts containing physical pivot samples, bounds on chart failures/near zeros, and the local Re G expectation at running g_N remain unproved. Restricted-chart conditional means do not equal the unrestricted actual ones until the missing bad-chart contribution is bounded. No trace estimate on arbitrary nonadmitted interpolations and no massless normalization from m>0 has been assumed. No B02 credit.

## Exact mass-pressure expression for the missing expected rooted trace

Let d=12V and F(m)=log Z(m) for the original normalized-Haar physical compact partition before dividing by Z. For m>0 each Pf is positive. Since I−D=(I−D_m)/(1−m), the actual derivative in the original law is
    2(1−m) F'(m)=E_phys Tr Re(G_m)−d
(with m<1; no self-energy subtraction). True AP translation invariance holds for the diagonal color/spin trace; the antiperiodic boundary sign is a spin-bundle gauge choice, canceled on diagonal. Thus for any scalar translate of a fixed W_e, the expected Ward trace in §1 is
    E Tr W_e[(1+m)Re G−I]W_e
      = m Tr W_e² + 2(1−m²) (Σ_x W_e(x)^2/V) F'(m).
Here spacetime V is the number of sites and Tr includes spin and color. Hence the desired uniformly bounded expected local rooted trace at m≈μ/N is exactly a bounded physical mass derivative *per site*, not a new assumption about donor resolvent decay.

Native GW eigenpairs and Majorana degeneracies make the physical Pf a mass polynomial with nonnegative coefficients at positive m (zero-mode factors nonnegative, nonzero spectral factors are powers of λ²+(1−λ²)m² with nonnegative integer multiplicity). The original gauge integral preserves those coefficient signs; log Z(e^s) is convex. If one inserts the actual uniform O(V) pressure gap from thermal lower Z(0) and pure Wilson upper Z(m0) for fixed m0>0, that convexity only gives mF'(m)≤CV/log(m0/m). At physical m=μ/N the resulting local Re G bound is O(N/log N), not the O(1) needed for the small influence claim. So the exact pressure reformulation is useful but not itself closure.

Exact replay check_OVERLAP_EXTERIOR_PF_SCORE_GW_ROOTED_INFLUENCE.mjs executes 7,380 rational checks of native GW normalization and mass derivative identities.
