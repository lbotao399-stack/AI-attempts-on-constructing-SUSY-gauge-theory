# Stationary physical clock kernel and its protected spectral filter

Original positive μ_G reference at physical m=a0/N, β=4logN, literal fixed masks M_i=N f_i(x/N) on t=0,N/3 (nonnegative). Same actual AP. Stationary random cut Metropolis pair from 18:42, with cut uniform over ≥cN distant cuts, both endpoint marginals actual μ_G at each cut, and ΔD_m=B_t C_t B_t, ||C_t||≤Ca for seam amplitude a.

Define H=D_m†D_m and K=m²H^-1∈[0,1]. Original GW normality gives Re D_m^-1=(I+m H^-1)/(1+m), so ΔK=(1+m)m Re Δ(D_m^-1) exactly (constant contact cancels). For F rigid clock operator, e.g. F=(M_1^1/2,M_2^1/2), c=Tr F†K F=m²||D_m^-1 F||_2², also same with D_m^-† (normality). Thus 18:42 exact resolvent identity, joint Cauchy and Σ B_t²≤C I give
 E ||F†(K'−K) F||_1 ≤ C a/(mN) E c,
or cross-block bound C a/(mN) sqrt(E Tr M_i K · E Tr M_j K). At m=a0/N the relative factor is O(a), in terms of genuine regulated one-clock marginals rather than arbitrary unknown propagation norms.

For T=F†K F PSD with diagonal blocks A,B and off-diagonal C, retain the signed mixed contraction b=Tr A Tr B−Tr C†C≥0. Its homogeneous trace quotient κ=b/(Tr A+Tr B), zero at zero, is globally C-Lipschitz in trace norm. Indeed along a straight PSD segment with S=Tr A+Tr B, |db|≤C S||dT||_1 using ||C||≤S, and 0≤b≤S²/4; quotient derivative bounded by C||dT||_1. Therefore actual stationary change of κ has expectation absolute value ≤C a/(mN) E c, keeping both terms with original masks. This κ finite-m normalized contraction is not itself the original scored G_q source ratio.

For integer p≥1 define K^p to select exact zero modes as p increases. Avoid applying adjointed ΔG together with wrongly associated dressed endpoint. Instead exact positive resolvent identity is
 ΔK=−m² H'^-1[(ΔD_m)† D_m + D_m'† ΔD_m] H^-1.
In telescoping K'^p−K^p=Σ_(j+k=p−1) K'^j ΔK K^k, the first term has left K'^jH'^-1=m^-2 K'^(j+1) on repaired endpoint and right D_m H^-1 K^k=D_m^-† K^k on original; second term has left K'^jD_m'^-1 on repaired and right m^-2K^(k+1) on original. Thus each term after F compression and B_t C_t B_t has left and right half seam factors each depending only on its own endpoint and fixed marks. For first term stationary cut-Cauchy yields
 C a/(mN) sqrt(E Tr F†K^(2j+2)F · E Tr F†K^(2k+1)F).
Second term has exponents 2j+1,2k+2. Since K≤1, total ≤C p a/(mN) E c. Apply same Lipschitz quotient with T_p=F†K^pF to bound actual finite-cut movement in filtered mixed contraction. No acceptance-conditional marginal change used.

At each finite N, K^p↓P_0, literal protected kernel, as p→∞. To pass along growing N with manageable angle p a=o(1), precisely need relative control of E Tr[F†(K^p−P_0)F], or sector-specific corresponding signed clock localization estimate. Existing global CLR #σ≤s≤C(1+Vs⁴+E) cannot suppress true unprotected σ≪m clock-local modes; 18:12 proves deterministic possibility under almost-full AP phase density and small-action geometry. Neither the desired original scored ratio, normalization tying sector weights to p_red, nor this local spectral-filter error is established. No score.
