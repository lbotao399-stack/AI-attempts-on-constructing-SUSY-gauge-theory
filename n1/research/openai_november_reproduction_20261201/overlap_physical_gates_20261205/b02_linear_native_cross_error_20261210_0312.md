# Linear hard-cross error in the genuine mixed source pressure

Use the actual B02 opposite-slice source columns, coefficient strengths \(s,t\ge0\), and \(L^2=D^*D\) on an invertible native field. Form the combined terminal column \(S=(\sqrt{s}T_+,\sqrt{t}T_-)\), of fixed number \(r\) of complex columns. The exact joint pressure on this field is \(P=p_0\det(G)^{1/4}\), where \(G=I+S^*L^{-2}S\).

Use the actual low spectral filter \(0\le F_{\rm soft}\le L^{-2}\) from the analytic hard/soft separation. Define \(\widehat G\) by keeping the diagonal blocks of \(G\), replacing only the off-diagonal blocks by the two adjoint cross terms of \(S^*F_{\rm soft}S\). The key positivity is at the **unnormalized block** level:
\[
 \widehat G=I+S^*F_{\rm soft} S+
 \operatorname{diag}\left(
 sT_+^*(L^{-2}-F_{\rm soft})T_+,\;
 tT_-^*(L^{-2}-F_{\rm soft})T_-
 \right)\ \succeq I.
\]
Also \(G\succeq I\). The norm of the full off-diagonal block difference is exactly the norm of its upper-right block, so the actual cutoff-uniform analytic estimate gives
\[
 \|G-\widehat G\|\le \delta,\qquad
 \delta=C\sqrt{st}\,u^{-2}e^{-cud}.
\]
Along the straight segment between these two **finite terminal Gram matrices**, every eigenvalue is at least one, and
\[
 \left|\log \frac{\det(\widehat G)^{1/4}}{\det(G)^{1/4}}\right|
 \le \frac{r}{4}\,\delta .
\]
Indeed the exact logarithmic derivative at each interpolation point is \(1/4\) times the trace of the inverse times the block change, and the inverse norm is bounded by one. This is a finite matrix interpolation, not an interpolation of gauge configurations or source laws.

Consequently replacing the cross term in the **genuine mixed determinant finite difference** incurs on invertible fields at most
\[
 |\Delta P-\Delta\widehat P|
 =|P-\widehat P|
 \le (e^{r\delta/4}-1)P .
\]
All one-sided determinants cancel because they are unchanged. The ordinary normalized loss factor also changes by at most \(e^{r\delta/4}-1\): the Fischer inequality gives \(P\le p_0 f_+f_-\), and \(\widehat G\) has the same diagonal blocks. This improves the earlier dimensionless fourth-root Hölder error to **linear** in \(\delta\), and the pressure error is relative to the actual joint pressure rather than requiring a separate product of two large one-sided responses. For \(d\asymp N,\ s,t\asymp N^{-2},\ u=\beta^\gamma/N\), the relative bound is \(O(\beta^{-2\gamma}e^{-c\beta^\gamma})\), pointwise on the rough admitted locus.

The rank-four exact zero sector is not approximated: keep its actual saturated finite-source coefficient unchanged, and similarly leave all other zero-sector terms untouched. Since the pressure comparison uses no sign assumption, under integration it controls the error by the same factor times the **actual positive joint pressure** of the invertible fields, not by an unweighted density estimate. If only rank-two one-side controls are available, \(f_\pm^2\le1+s_\pm\operatorname{Tr}(T_\pm^*L^{-2}T_\pm)/2\) by AM–GM, so Cauchy–Schwarz makes the first projected susceptibility sufficient for a prefactor bound. The current proof supplies neither that native first moment nor the weighted soft cross term. No B02 credit is assigned.
