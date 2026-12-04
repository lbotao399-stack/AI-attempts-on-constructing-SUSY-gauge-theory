# Reference-only transport of native AP odd seam defects

Retain the exact reflected Wilson history, AP gluing, onsite cubic and its adjoint, original two clocks, and comparison ratio \(r_0\) of AP_NATIVE_REFLECTED_INHOMOGENEOUS_SEAM_ODD. All replacements are actual \(SU(2)\) spatial links; temporal seam and reflection are unchanged. Whole factors modified on either side of the source must leave the marked halffactors intact, as in that theorem. The old \(16384^d\) defect cost can be replaced by reference-only one-particle condition numbers, even when the new fields are strong.

For each original whole factor \(F_t\), let \(S_t\) denote its native Nambu matrix. Put \(v_t=\|S_t^{-1}\|\), \(H_t\) the ordered **reference** subproduct of the whole factors strictly between \(F_t\) and its outer end opposite the source, \(C_t=\kappa(S(H_t))\), and \(D_t=\sum_e\|\operatorname{Ad}U'_e(t)-\operatorname{Ad}U_e(t)\|\). On the right side use the reference adjoint product, leaving the singular values unchanged. Then
\[
 r\ \ge\ r_0\,\exp\!\left[-1728\sum_t v_t C_tD_t\right].
\tag{1}
\]
One may calculate \(C_t\) with its actual order and geometry or bound \(C_t\le\prod_{j\in H_t}\kappa(S_j)\). The bound makes no assumptions on the size or simultaneity of the replacements beyond the displayed budget.

## Exact reference-only change of product

For a product \(M=F_d\cdots F_1\), write \(F'_j=G_jF_j\), \(G_j=F'_jF_j^{-1}\). With all original factors on the right, the exact relative multiplier is
\[
 M'M^{-1}=(H_dG_dH_d^{-1})(H_{d-1}G_{d-1}H_{d-1}^{-1})\cdots(H_1G_1H_1^{-1}),
 \qquad H_j=F_d\cdots F_{j+1}.
\]
This follows by successively moving the original factors past the new relative factors; it holds for arbitrary invertible factors. In particular no changed factor is inside a conjugation. For each \(j\), using the native spatial-link estimate \(\|S'_j-S_j\|_1\le864D_j\) from AP_NATIVE_REFLECTED_INHOMOGENEOUS_SEAM_ODD gives
\[
 \|S(H_jG_jH_j^{-1})-I\|_1
 \le 864 C_jv_j D_j.
\]
The positive Gaussian polar/occupation bound \(\log\kappa(A)\le\|S(A)-I\|_1\) and submultiplicativity apply factor by factor. The right-relative version is obtained by adjoint and reversed order. Apply the two resulting multipliers to both reflected marked and unmarked halves. The ratio of their squared HS norms is reduced by at most the squared product of the two Fock condition numbers, proving (1); unchanged scalar factors and the actual modified AP partition are treated exactly as before.

## Homogeneous small-link reference: logarithmically deep defects

For zero gauge field with the same mass \(|m|\le1/2\), let \(b_0=1+m\), \(w=\sum_{i=1}^3(1-\cos k_i)\). The native free positive Nambu symbol has reciprocal eigenvalues \(e^{\pm E(k)}\) and
\[
 2\cosh E(k)=\frac{(b_0+w)^2+1+\sum_i\sin^2k_i}{b_0+w}.
\]
The sum of the sine squares is bounded above by \(2w-w^2/3\) by Cauchy–Schwarz. The resulting upper bound on \(2\cosh E(k)\) is
\[
 f(w)=\frac{(b_0^2+1)+(2b_0+2)w+(2/3)w^2}{b_0+w}.
\]
Its derivative numerator is \(b_0^2+2b_0-1+(4/3)b_0w+(2/3)w^2>0\) for \(b_0\ge1/2\), \(w\ge0\). At \(w=6\), \(f(6)=(7+m)+(7+m)^{-1}\). Thus each of the free one-particle norm and inverse norm is at most \(7+m\), with equality at the all-\(\pi\) spatial momentum when the cutoff is even. This uses the free principal branch \(E\ge0\); the temporal AP seam does not affect the static spatial factor.

For homogeneous, possibly noncommuting, reference links at time \(t\), write \(\eta_t=\sum_i\|\operatorname{Ad}U_i(t)-I\|\). Each shift's operator difference from the free shift is at most the corresponding summand. The native \(b,P,L,B\) estimate used for the trace norm in the older proof can instead use operator norms: \(\|\Delta b\|,\|\Delta P\|\le\eta_t\), \(\|\Delta b^{-1}\|\le4\eta_t\), and hence \(\|S_t-S_{\rm free}\|\le (2\cdot4\cdot8+16\cdot5)\eta_t=144\eta_t\). Moreover a native canonical Nambu matrix is orthogonal for the real CAR bilinear form in a normalized Majorana basis (equivalently for the conjugated symmetric unitary bilinear in Nambu coordinates). Hence its inverse has the same operator norm as itself by transpose and unitary invariance. Both norms thus obey
\[
 \|S_t^{\pm1}\|\le 7+m+144\eta_t.
\]
No such small-link restriction is needed on the replacements.

In the pinned reference \(\lvert m\rvert\le 1/N\), \(\eta_t\le K/N\) with fixed \(K\), put \(V_N=7+(1+144K)/N\). Then (1) applies with \(v_t\le V_N\), \(C_t\le V_N^{2d_t}\). For any \(\alpha>0\), a family with \(\sum_t D_t=O(N^{-\alpha})\) and all distances \(d_t\le\alpha\log N/\log49+O(1)\) satisfies \(\sum_t v_t C_tD_t=O(1)\), since \(V_N^{2d_t}/49^{d_t}=e^{O(d_t/N)}\). It therefore retains \(r\ge cN^{-9}\) for a cutoff-independent \(c>0\). In this example the weak defects can be genuinely noncommuting and spatially inhomogeneous even at depths tending to infinity. More generally (1) permits any actual reference transfer cost, not just the worst one-body growth estimate. The estimate does not show a uniform bound for order-one defects at distances of order \(N\).

The exact replay tests product telescoping with rational noncommuting replacement fixtures and the free Wilson corner bound through the derivative numerator and a rational upper-bound audit. This is an original fixed-reflected-history result, not a Gauss-integrated odd norm, ambient probability or scoring gate.
