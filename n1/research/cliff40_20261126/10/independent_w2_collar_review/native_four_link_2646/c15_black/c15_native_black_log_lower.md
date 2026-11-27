# True broad-event Kbar lower from original black Haar factor logs

Same original neighboring q,r full physical angular law, genuine Q4 coarse adjacency, same fixed V, complete actual labels and native StepData pins as c15_pair_wilson_cross_attn.md (80c3c9dc79827f07097561ce9905fa5c48de73b4c232e2104fecfeb96f86e5a5), c15_native_q4_event_atten.md (9910e85bcb6525137cfe47f6288ebc80b76bfb2974b174ea5d3470552aeb44cf), c15_pair_spin_hop_lift.md (d489e3c1c7136d1cf589455d57903b29c10bb540a3ca0c876952b9d629f88ddb). Diagnostic m=−1/2592, Wilson β=8, independently z=log2; no ambient seven-column claim, no sampling. The lower does NOT introduce a scalar orientation comparator or conditional label independence.

Let Z(s)=E_{S³ Haar} exp(s q_0). From its exact positive series, Z solves Z''+(3/s)Z'=Z. Thus f=Z'/Z solves f'+3f/s+f²=1. The explicit subsolution g=s/4−s³/96 satisfies g'+3g/s+g² =1+s^4(s²−48)/9216≤1 for s²≤48. To compare without an unproven initial-sign assumption, integrate the inequality for f−g with positive integrating factor s³ exp(∫(f+g)); transformed difference has zero limit at s=0 and nonnegative derivative. Therefore f≥g throughout s²≤48 and
       log Z(s) ≥ s²/8 − s^4/384.
This is valid on every actual local field radius, since each black degree four and original combined bond norm≤2 gives s≤8z<sqrt(48).

For any fully fixed genuine original shared site/bond tag outcome t, keep all its oriented native matrices M_bw and exact Haar. Condition on the eight white Haar variables, integrate black Haar exactly:
       Kbar = E_(tags,white) ∏_b Z(z ||Σ_{w~b} M_bw g_w||).
Complete original tags and their conditional masses are unchanged. Apply Jensen to the log product jointly over original tags and white Haar. For one fixed black field block let X_i=M_i g_i, m_i=E||X_i||², C_i=E X_i X_i^T. They are independent, symmetric, centered only at this stage of fixed genuine tags; each m_i≤4, ||C_i||≤1 and E||X_i||⁴≤4 m_i. Exact fourth-moment expansion:
 E||Σ_i X_i||⁴ = Σ_i E||X_i||⁴ +Σ_{i<j}[2m_i m_j+4 tr(C_i C_j)].
Here m_i m_j≤2(m_i+m_j) and tr(C_i C_j)≤min(m_i,m_j)≤(m_i+m_j)/2. With four true neighbors, this controls local fourth by (4+3·6) Σ_i m_i=22 Σ_i m_i. Original orientation signs and shared tags do not have to factor. The original global stripped H satisfies E_(Haar) H²=(1/4)Σ_b Σ_i m_i for each tag. The black logarithmic bound and Jensen therefore give for EVERY pair q,r
     Kbar(q,r) ≥ exp[(z²/2 − 11 z⁴/48) E_(tags,Haar)(H²|q,r)].
Its coefficient >.1873 is positive. This converts a genuine low-order original orientation moment into a useful exponential rather than only cosh lower; it does not claim exact values of Kbar or its full high moments.

Now Jensen AGAIN under the same actual coupled Wilson law ν and exact event conditioning from cross_attn. For A' (both traces bad, minus the previously paid infinitesimal non-axial exception) ν(A')>.84 and actual E H²>24.943 by the pinned shared-label path calculation. Complement ν(A^c)>.1161 and actual E H²>23.16. Exact positive-series arithmetic gives
  E_ν[Kbar|A'] >106,       E_ν[Kbar|A^c] >76,
improving prior 15.95 and 14.06. The route proof also gives pointwise >33.7 throughout the true axial region if needed. Both new means apply to broad physical Haar/Wilson sets; there is no replacing by flat endpoints or good caps.

Retain actual upper means Kbar_A<7700 and Kbar_Ac<8563, true varying lift .78<L/L(T,T)<25/24, ν(A)<.8839 and previous upper bound on ν(A^c) from coupled PSD. Using matched raw numerator and complement over same Wilson normalizer gives
             .0464 < Pr_native(A) < 1−.000969 .
This is a true two-link weighted probability narrowing; still far from precise actual odds and does NOT prove the signed denominator at diagnostic m. That would require actual ambient seven-link and exterior moments or other same-law signed suppression. The newly visible gap is now ratio of conditional means of Kbar, not absence of any native lower.

Replay python3 -I -B verify_c15_native_black_log_lower.py for exact rational constants, using prior exact cross-attn H2/upper/measure evidence. No sampling/GPU/publish.
