# X3: regular near-zero Pf minor compensation for the original zero-mass spacer reader

Retain the native AP identity-spacer geometry and the genuine original ordered six-field epsilon-color cubic reader, zero bare mass, with actual positive Ward-compatible endpoint Wilson-sign gaps. The two marks are at distance R inside the same macroscopic deep pinned spacer. The domain may contain arbitrary dense variable gauge links outside and nearzero invertible overlap matrices; there is no assumed inverse bound on these regular histories. Keep the original unmodified Wilson–Haar/collar measure \(d\nu(U)\), and \(Z_0=\int P_U(0)d\nu(U)>0\). On regular histories \(P_U(0)>0\) by real Majorana orientation and positive-mass continuity, while it vanishes on singular histories. Raw singular terms are accounted for separately. No assertion of unrestricted spacer prevalence.

## Exact skew source splitting, not inverse norm cubed

Set \(A_U=CD_U\) and use its exact skew inverse K on a regular history. If the prescribed bare left-source convention attaches an overall minus to this covariance, retain the identical sign on the actual and reference Wick forms; all estimates below compare the same ordered six-leg polynomial. Let \(e_i\) be each original single-spin-color source vector, including any fixed charge/testing spin. Define \(w_i=\chi_i A_f^{-1}e_i\) using the free AP operator f and the same macroscopic interior cutoff as in 02:42. The exact algebraic residual
\[
 v_i(U)=e_i-A_U w_i
\]
obeys \(\|v_i(U)\|\le C N^{-2}\) uniformly, including nearzero and singular history limits: use the free cutoff commutator and the exponentially small actual–free sign difference on the support of \(w_i\); \(\|w_i\|\le C\). Ordinary transpose here is the correct skew Grassmann transpose. Exactly,
\[
 e_i^T K e_j
 = B_U(i,j)+v_i^T K v_j,\quad
 B_U(i,j)=-w_i^T A_U w_j-w_i^T v_j+v_i^T w_j .
\]
The operator \(B_U\) is skew and differs from its free version \(B_f\) by an exponentially small fixed-entry error. In the free color-covariant reference the onsite \(B_f\) entry between different colors is zero. Its cross entries are \(O(R^{-3}+N^{-3})=O(R^{-3})\) for \(R\le cN\), by subtracting the free residual contraction, whose value is \(O(N^{-3})\) using the bounded free AP inverse scale N. The literal epsilon cubic uses each color only once, so its onsite \(B_U\) contractions are exponentially small and all deterministic B factors cost at most \(C R^{-3}\).

Expand the true six-leg Pfaffian of \(B_U+V^T K V\) by subsets, with \(2j\) residual legs, \(j=0,1,2,3\), not by powers of \(\|K\|\). The residual Pf minor obeys
\[
|\operatorname{Pf}(V_J^TKV_J)|
 \le \|{\textstyle\bigwedge^{2j}}K\|^{1/2}\prod_{i\in J}\|v_i\|
 \le C N^{-4j}\prod_{i=1}^j \nu_i.
\]
The first inequality follows by squaring to the determinant and using the exterior operator norm and the Gram volume of the column vectors. Here \(\nu_i\) are the top j inverse singular values counted in skew pairs. Because C is unitary and exact native \(H=\gamma_5D\) has conjugate pair symmetry off 0 and ±1 and quaternionic degeneracy, each actual nontrivial \(\lambda^2=H^2\) quartet supplies at most two inverse skew pairs per native mass factor. This is the required Pauli saturation; bounding by the cube of the top inverse pole would lose it. \(\lambda=1\) pairs are harmless.

## Moment criterion with exact native mass coefficients

At a regular endpoint \(P_U(m)=P_U(0)\prod_h(1+m^2 q_h)\), \(q_h=(1-\lambda_h^2)/\lambda_h^2\ge0\), with h indexing the physical quartets. Let \(e_1,e_2\) be the elementary symmetric polynomials in q. Partition the j selected inverse pairs into lists of lengths \(\lfloor j/2\rfloor\), \(\lceil j/2\rceil\), with no repeated quartet within either list. This is possible since each quartet repeats at most twice, and for j≤3 follows by direct cardinality. Products in either list are square roots of products of distinct \(1+q_h\). For j=1,2,3 respectively this yields the pointwise factors
\[
 \sqrt{1+e_1},\qquad 1+e_1,\qquad
 \sqrt{(1+e_1)(1+e_1+e_2)} .
\]
On multiplying by the actual \(P_U(0)\), these integrate by Cauchy–Schwarz. Exactly \(P_U(0)e_j=[m^{2j}]P_U(m)\) on regular histories. Define \(M_{2j}=Z_{2j}^{\rm reg}/Z_0\) with \(Z_{2j}^{\rm reg}=\int_{\rm reg}[m^{2j}]P_U(m)d\nu(U)\). The integrated regular comparison to the free Wick expression, carrying the actual denominator, has error at most
\[
 C\big[
 N^{-4}R^{-6}\sqrt{1+M_2}
 +N^{-8}R^{-3}(1+M_2)
 +N^{-12}\sqrt{(1+M_2)(1+M_2+M_4)}
 +N^{-3}R^{-6}+e^{-cN}
 \big].
\]
The last power term restores the free residual contributions; \(B_U-B_f\) adds only exponential error. All odd-source phases are still the original ones; one subtracts the exact oriented free reader and bounds the absolute error. No sixth mass coefficient, high power of a regular inverse norm, or massively inflated \(Z_{1/N}\) is used. If actual ratios obeyed \(M_2=O(N^4)\), \(M_4=O(N^8)\), and the h=4 restricted coefficients obeyed the same natural mass-coefficient scales, the regular and independently bounded singular errors would both be small relative to \(R^{-9}\) for \(1\ll R\ll N^{2/3}\). These ratios, not mere formal polynomial positivity, are the necessary quantitative work.

## Sharper test isolating the problematic soft quartets

Choose any \(\tau\le1\), and let \(e_{j,<\tau}\) keep only \(q_h\) for \(\lambda_h<\tau\). This is a diagnostic of the original spectrum, not a replacement Pfaffian or mass. Any selected inverse skew pair obeys \(\nu\le\sqrt{\tau^{-2}+q_h\,\mathbf1_{\lambda_h<\tau}}\). The two lists now use \(L_1=\tau^{-2}+e_{1,<\tau}\) and \(L_2=\tau^{-4}+\tau^{-2}e_{1,<\tau}+e_{2,<\tau}\) in place of the two square-root factors. With \(M_{2j,<\tau}=Z_0^{-1}\int_{\rm reg}P_U(0)e_{j,<\tau}d\nu(U)\), the same comparison follows by replacing the three coefficient multipliers by
\[
 \sqrt{\tau^{-2}+M_{2,<\tau}},\quad
 \tau^{-2}+M_{2,<\tau},\quad
 \sqrt{(\tau^{-2}+M_{2,<\tau})(\tau^{-4}+\tau^{-2}M_{2,<\tau}+M_{4,<\tau})}.
\]
Hard modes incur only \(\tau^{-1}\) per pair, regardless of their extensive number. On \(h=4\) the earlier singular companion similarly bounds the reduced \(\|D^+\|^2\) by \(\tau^{-2}+e_{1,<\tau}\) over the nonzero quartets. Use the exact restricted weights \(Q_2=Z_0^{-1}\int_{h=4}p_{\rm red}d\nu(U)\) and \(Q_{4,<\tau}=Z_0^{-1}\int_{h=4}p_{\rm red}e_{1,<\tau}d\nu(U)\). The singular contribution divided by \(Z_0\) is at most
\[
 C N^{-8}\left[(R^{-3}+N^{-3})Q_2+
          N^{-4}\sqrt{Q_2(\tau^{-2}Q_2+Q_{4,<\tau})}\right]
\]
plus exponential terms of the same moment type. All higher singularities vanish for the six-leg insertion in the actual untwisted domain.

At \(\tau=\Lambda/N\) fixed \(\Lambda>0\), concrete same-law low-quartet requirements \(M_{2,<\tau},Q_2=O(N^2)\) and \(M_{4,<\tau},Q_{4,<\tau}=O(N^4)\) would suffice for the genuine zero-mass ordered cubic sign throughout \(1\ll R\ll N\) on this geometry. Indeed the normalized regular errors relative to \(R^{-9}\) are then bounded by constants times the first three powers of \((R/N)^3\), and the singular errors by its second and third powers. This makes the exact unresolved normalization a low-quartet ratio rather than an ultraviolet mass-polynomial ratio. These requirements have not been shown on arbitrary admitted dense slabs, and no ambient positivity, canonical arbitrary odd source or scoring gate follows.

Exact algebra replay: 1,500 deterministic integer inverse-singular fixtures (six doubled quartet slots each, variable hard threshold) checked all 4,500 squared top-one/top-two/top-three skew-pair bounds in BigInt, with no mismatch. This verifies the elementary list estimate, not the native low-quartet moment ratios.
