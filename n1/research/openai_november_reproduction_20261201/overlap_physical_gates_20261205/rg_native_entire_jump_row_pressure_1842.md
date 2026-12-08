# Entire native jump-row removal, no reduced Palm inverse needed

Original AP adjoint overlap, physical m=a/N and fixed actual positive q regulator, canonical collar and β=4log N. Diagnostic actual real index tilts |h|≤cβ, Extends the [earlier native relative influence bound](rg_native_rare_relative_index_pressure_1642.md) to all one-edited spectral modes; yields unconditional N²/logN prefactor for native index pressure (still no macroscopic clocks).

## Uniform trace audit for fixed j transition
Fix any admitted U→U_j cavity transition (not drawn typical), choose i uniform far cavity, and allow arbitrary admitted U_i edit in i. At each literal fixed positive regulator load, denote D_m,G base, D_(m,i),G_i and D_(m,j),G_j endpoints, Δ_i,D_i−D_m etc. Use actual factor Δ_i=B_i C_i B_i with ||C_i||≤C, each B_i fixed-size HS anchor and Σ_translates B_i²≤C I. Uniform inverse norms ≤CN (physical GW mass). The true two-cavity normalized offdiag determinant is det(I−E_ij E_ji) up to negligible same-history linearization error at dist≥C log N, and E_ij E_ji=C_i B_i G_i Δ_j G_j B_i. All Hilbert norms here counting; trace norm uses finite regulator matrix.

Set X_j=Δ_j G_j=I−D_m G_j. Fixed K-link sign rank staircase for Δ_j gives s_l(X_j)≤CN exp(−c l/K), using ||G_j||≤CN, no assumption on exact or nonzero soft modes. Choose **right singular projection L_j on X_j**, rank r=O(K log N), so ||X_j(1−L_j)||≤N^-A for any prescribed constant A. It need not commute with G_j or lie in exact kernel. Tail contribution trace ≤C N ||X_j(1−L_j)|| ||B_i||_HS²≤C N^(1−A), uniformly.

Exact retained identity replacing earlier exact-kernel-only algebra:
 G_i X_j L_j=G_i L_j−G_j L_j+G_i Δ_i G_j L_j.
Indeed G_i D_m=I−G_iΔ_i, and X_j=I−D_m G_j. There is no projected chiral restriction and no denominator approximation. For first term, exact Woodbury B_i G_i=(I+B_i G B_i C_i)^−1 B_i G with inverse I−B_i G_i B_i C_i of norm ≤CN, so
 avg_i ||B_i G_i L_j B_i||_1
 ≤[(C N²/V)||G L_j||_HS²]^(1/2)[Cr/V]^(1/2) ≤C N² r/V.
This is uniform in arbitrary i replacement (Woodbury bound holds for each, reference G and L_j fixed). Second term uses same Cauchy with fixed G_j, giving C N r/V. Third term anchored Δ_i=B_i C_i B_i is bounded by \|B_i G_i B_i C_i\| times second, so C N² r/V. Outside fixed ||C_i|| harmless. Thus full averaged trace norm of E_ij E_ji ≤C N² K log N /V=C log N/N² for fixed K, ALL protected and nonzero modes included. As no assumption needed on L_j kernel, current jump Palm reduced inverse upper no longer necessary for this gain. Uniformly transfers to actual forward/reverse selected i laws. Absolute trace controls min(1,|log abs det(I−E_ijE_ji)|) by small trace determinant series and clipping; fixed q sum carries actual signed coefficients. Gauge and index tilt cancel in local interaction by separated supports and exact index additivity.

## True variance and index pressure
The two-sided normalized conditional TV lemma from 16:12 now gives avg_i TV(p_i at U vs at U_j)≤C logN/N² conditional on EVERY fixed j transition, not an average under original dynamics and no rare-product normalization problem. This holds reverse orientation by swapping U,U_j and same proof. Conditional pair index additivity with exterior of BOTH cavities frozen permits bounded-test TV estimate of <s_i,s_j> as before, s_i=(I−P_i)I. Multiply influence by actual |Δ_j I|≤(Δ_j I)² and average actual reversible j refresh; close random pairs contribute O(log⁴N/V) d_h, negligible. For iid catalog size L the Rayleigh Cauchy argument therefore gives
 F_N''(h)=Var_μh(I) ≥ c L d_h/[1+C L logN/N²].
Take L≈N²/logN (iid allowed; each far pair bound applies separately, no requirement all catalog pairs distinct), or arbitrarily many repeats giving same saturation. Since d_h≥exp(−C log²N) from broad exterior true compact charge insertion at same fixed q, uniformly |h|≤cβ,
 F_N''(h) ≥ c (N²/logN) exp(−C log²N), and
 F_N(h) ≥ c h² (N²/logN) exp(−C log²N)
using spatial parity at zero index tilt. This improves N-prefactor without any generic minimum nullity, pure chirality or Palm reduced inverse hypotheses. It remains a vanishing finite-volume lower, not extensive susceptibility or protected macroscopic clock support. Limiting loss now local physical surgery p*=exp(−C log²N) and global sign operator effective rank/logarithm, not a demonstrated harmful Palm factor. No score change.
