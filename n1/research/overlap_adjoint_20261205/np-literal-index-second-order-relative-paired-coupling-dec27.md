# Positive paired literal-index coupling: exact relative second-order obstruction

December 27 UTC, signed Dot finite-jet lane. Research-only. This is not an absolute correction to the lattice supercharge coefficient, a new score, or a beyond-all-orders effect. It uses the fixed selected low physical family, not a raw coarse or auxiliary high-state density. Primary source pins and hypotheses are those of the already audited `np-topological-literal-profile-relative-obstruction-dec27.md`: adopted #1018 literal index-to-divergence bridge (f2b441d84), exact spectral anomaly partner #1019 blob85b44313e, Algebra 5d6e73239bb2937d3225e85794f27910c7446791, Running witness fc25eb5e0e1942bc56f8295f3e91f6762e24fed1, finite-list separated relative ShortDistance norms and fixed cutoff-then-volume selection. No spin-two normalization is changed.

## 1. Positive operational paired schemes

Let h be a fixed compact smooth nondegenerate positive-Euclidean-time test, h_r(x)=r^{-4}h(x/r), with reflected supports disjoint. Set
```
a_q = a_0 L^{-q},   β_q ~ b q log L,   b=3/π²,   g_q²=4/β_q,
f_q=G_q(a_q)=a_q^8 ||q_top(h_{a_q})Ω||²,
q_top=ν/4,   c_h=G_{q,*}>0.
```
The fixed canonical stripped free normalization G_{q,*} uses the previous literal-index operational definition. Under its audited scalar derivative pairing and UV running amplitude,
```
f_q ~ A/β_q² = A' q^{-2},    A>0, A'=A/(b log L)²>0.
```
The same proof gives the actual mesoscopic adjacent slope −2b for f in β/(n log L) units and H_top→H_∞>0 when the O MOM reader is fixed. It does not fix f's next coefficient.

For a fixed integer l≥1 let h^{(+l)}(z)=L^{4l} h(L^l z), h^{(-l)}(z)=L^{-4l}h(L^{-l}z). They are two fixed valid separated profiles, with stripped canonical free constants L^{±8l} c_h. The positive literal operational couplings satisfy exactly
```
k_+(q)=g_top,+l^4(a_q)= f_{q+l}/c_h,
k_−(q)=g_top,−l^4(a_q)= f_{q−l}/c_h,
k_0(q)=f_q/c_h.
```
Indeed G_{h^{(l)}}(a_q)=L^{8l}f_{q+l}, with the same factor in the free denominator. At large q both shifted profiles are in the same selected physical family; l is fixed, independent of q. Define the two positive paired probe rules
```
k_A=(k_++k_−)/2,   k_G=√(k_+k_−).
```
These are fixed explicit operations performed on two independently normalized physical reflected Gram measurements. Arithmetic average is a positive norm on the direct sum of the two probe copies with equal weights. The geometric average is a positive scalar function of the same two positive measurements. Neither is asserted to be the norm of one local smeared operator; the purpose is an operational pair comparison with the same literal ν/4 and common O, q, J, D. They do not introduce a freely chosen finite scalar density normalization or change q itself. Define R_X=|κ_M(a_q)|²/k_X for X=0,A,G,+,−, with the exact same physical κ_M and O MOM profile throughout. All R_X have the same nonzero leading limit R_∞ under the original leading product theorem. In particular R_A/R_B=k_B/k_A exactly, regardless of the still-unknown absolute κ.

## 2. Exact second-difference theorem from the leading amplitude alone

**Lemma.** If u_n>0 and u_n~C n^{-2}, C>0, then
```
limsup n^4 (u_{n+1}+u_{n-1}−2u_n) ≥ 6C.
```
For finite M>n an elementary telescoping identity is
```
Σ_{k=n+1}^M (k−n) [u_{k+1}+u_{k−1}−2u_k]
 = u_n −(M−n+1)u_M +(M−n)u_{M+1}.
```
The two boundary terms vanish as M→∞ because M u_M→0. No absolutely convergent sum of signed differences is assumed. If the stated limsup were below 6C, choose B<6C with the summands bounded above by B k^{-4} for every sufficiently large k. The finite identity then yields u_n≤B Σ_{k>n}(k−n)k^{-4}. This sum is n^{-2}(1/6+o(1)), by the integrable Riemann sum for (x−1)x^{-4} on [1,∞), whose integral is 1/2−1/3=1/6. It contradicts n²u_n→C. This argument also works if B≤0, since the limiting bound would contradict positivity directly.

Apply the lemma on each residue class q=q_0+n l. Then f_{q_0+n l}~(A'/l²)n^{-2}. Multiplying by q⁴ gives
```
limsup_{q≡q0 mod l} q⁴ [f_{q+l}+f_{q−l}−2 f_q] ≥ 6 A' l².
```
Since q² f_q→A',
```
limsup β_q² (k_A/k_0−1) ≥ 3 b²(l log L)² > 0.            (T1)
```
Both k_A/k_0 and its inverse tend to one by the leading f asymptotic. Since g_q^4=16/β_q² (not 4/β_q²), the lower limit superior in relative g_q^4 units is at least 3 b²(l log L)²/16. Along an infinite subsequence of each residue class the exact inverse R_A/R_0=k_0/k_A is below 1 by at least c g_q^4 for any c strictly below that coefficient, eventually. No smooth perturbative remainder or pointwise derivative was used.

If, in addition, the same-q weak2 physical dilation limit is established, namely
```
log(f_{q+l}/f_q)=−(b/2)g_q² l log L+o(g_q²),
log(f_{q−l}/f_q)=+(b/2)g_q² l log L+o(g_q²),
```
then k_A/k_0=1+o(g_q²). Thus (T1) rules out equality through a remainder o(g_q^4), after its first relative g² term has canceled. It may leave an intermediate-order deviation or oscillating weak4 coefficient; (T1) alone does not establish a full even-power expansion.

If the stronger common radial weak4 expansion exists with its usual scale covariance and running dg²/d log r=(b/4)g⁴+o(g⁴), and ∂_{log r}log G_q=(b/2)g²+d_q g⁴+o(g⁴) with a fixed d_q limit and uniform variation across compact dilation intervals, then for A=l log L,
```
f(r e^±A)/f(r)=1±(b/2)A g² + g⁴[±d_q A +(3b²/16) A²]+o(g⁴).
```
This follows from integrating the log derivative and exponentiating: the logarithmic quadratic term is b² A²/16 and the exponentiation term is b² A²/8. The unknown d_q and all odd A terms cancel in the arithmetic mean. Conditional pointwise prediction:
```
(k_A/k_0−1)/g_q^4 → 3 b²(l log L)²/16,
(R_A/R_0−1)/g_q^4 → −3 b²(l log L)²/16.                (T2)
```
Do not assume this differentiability from the leading asymptotic or a discrete mesoscopic slope.

## 3. Exact arithmetic-geometric obstruction: no second-order radial regularity needed

A more direct signed comparison uses only the first *relative* pointwise shape if available:
```
k_A/k_G = cosh( ½ log[f_{q+l}/f_{q−l}] ) ≥ 1             (T3)
```
for every q. The actual audited mesoscopic first slope for fixed shifts gives, with n=n_q as in the earlier proof,
```
[β_q/(n log L)] Σ_{j=q}^{q+n−1} log[f_{j+l}/f_{j−l}]
       → −4 b l .
```
This is obtained by telescoping the finite sums of the +l and −l adjacent differences, using the same q±l shifted windows (β_{q±l}/β_q→1). Consequently, for any c<2b l log L, every sufficiently large such window contains at least one j with |½ log[f_{j+l}/f_{j−l}]|≥c/β_j up to a factor tending to one, and there is an infinite subsequence of such j. Since cosh z−1≥z²/2 for real z,
```
limsup β_q² (k_A/k_G−1) ≥ 2 b²(l log L)²,
limsup (k_A/k_G−1)/g_q^4 ≥ b²(l log L)²/8.                (T4)
```
The exact R_A/R_G inverses are always ≤1; along the subsequence they differ from one by at least the corresponding order g⁴. All ratios tend to one by the actual leading f. This is a rigorous **relative second-order lower bound** without a claimed two-loop expansion; it may be larger than that order if first-shape fluctuations have not been controlled. This relative bound is not merely a triangle-inequality inference about two unknown absolute corrections: its sign is exact at each q.

If the actual first-order same-q dilation limit in §2 is established, then A=l log L gives ½ log(f_+/f_−)=−(b/2)A g²+o(g²). Directly from cosh,
```
(k_A/k_G−1)/g_q^4 → b² A²/8,
(R_A/R_G−1)/g_q^4 → −b² A²/8.                            (T5)
```
No actual weak4 graph coefficient or beta2 is needed for this relative result. Both coupled positive prescriptions have identical first relative g² terms when such terms exist; their ratio is 1+O(g⁴). This is a fixed diagnostic that detects a higher-order physical-normalization difference after the first-order profile shift has canceled.

The user question concerns the absolute NP action compared to a known one-loop twist. These two explicit paired prescriptions demonstrate that exact finite normalization matters even when first-order relative changes cancel. No value is inferred for the original single-profile H_top coefficient, no physical equivalence to MS/holomorphic normalization is claimed, and the nonzero lower bound is an ordinary power of g—not an intrinsically beyond-all-orders contribution.

Signed Dot finite-jet lane. 

Independent same-family mathematical audit ACCEPT T1–T5 as stated: finite telescoping boundary terms and residue-class limsup, β² coefficients 3b²A² and 2b²A², g⁴ factors 3/16 and 1/8 respectively, sign of inverse ratio; positive fixed normalized paired probes leave O unchanged. The arithmetic/geometric comparison is explicitly a scheme-definition identity, not evidence of a higher-loop action. The result is a normalization warning/calibration and does not determine absolute fixed single-profile NLO or an intrinsic beyond-all-orders term.
