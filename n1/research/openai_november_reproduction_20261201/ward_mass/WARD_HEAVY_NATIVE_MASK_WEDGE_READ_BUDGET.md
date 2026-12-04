# Practical error and read budget for the native padded-mask Ward determinant

Use the positive native spatial effect and ordered two-step strips of WARD_HEAVY_NATIVE_FILTERED_PHYSICAL_SLICE.md, and the signed direct-sum stencil of WARD_NATIVE_WEDGE_RELATIVE_LOSS.md. All reads retain the same bare spatial lattice and actual \(m,\beta\), the original AP \(Z_N\), and the original spatial normalization. For one padding step on each half of the long arc at N36, centers are 2 and 14, padded \(N_t=38\), and the spatial mask is at slice 27. In units of the original Gram combine the raw padded reads with \(1/(Z_{36}L^2)\); if reported in \(Z_{38}\)-units restore \(Z_{38}/(Z_{36}L^2)\). This does not create an unrestricted trace measurement.

## A stable matrix uncertainty budget

For each of the two source sides \(X=(U_1,U_2)\) or \(X=(V_1,V_2)\) in the native determinant, let \(G=X^\dagger X\), \(J=X^\dagger E X\), and \(\Delta=\det G-\det(G-J)\). Suppose entrywise interval receipts have been converted to certified Loewner bounds \(G\preceq G_+\) and \(0\preceq J\preceq M\). Use
\[
 \Delta\le {\cal A}(G_+,M)
 :=\begin{cases}
 \det G_+-\det(G_+-M),&M\preceq G_+,\\
 \det G_+,&\text{otherwise}.
 \end{cases}
\]
There is no \(G_-\) in this upper area budget: using \(\det G_+-\det(G_--M)\) can lose the whole useful margin even when \(J=0\). Indeed the two-dimensional identity \(\Delta=\operatorname{tr}(\operatorname{adj}G\,J)-\det J\) is nondecreasing in \(G\) at fixed PSD \(J\), as the adjugate is the linear positive map \(\operatorname{adj}A=(\operatorname{tr} A) I-A\) on \(2\times2\) Hermitian matrices. After replacing \(G\) by \(G_+\), determinant monotonicity gives the stated bound. It is sharp from only the two matrix bounds: on the support of nonsingular \(G_+\), take \(J=G_+^{1/2}\min(I,G_+^{-1/2}MG_+^{-1/2})G_+^{1/2}\), with spectral min. If \(G_+\) is singular the area is zero. Do not replace two noncommuting upper bounds by their putative Loewner minimum.

To get \(M\), use one valid common rational tangent \(J\preceq A G+H B+K D\), with \(A,K>0,H<0\), where \(B\) is padded unmasked and \(D\) padded masked. Thus for a binomial-mask approximation with error \(D-D_{\rm poly}\preceq\epsilon B\) take
\[
 M=A G_+ + H B_- +K D_{{\rm poly},+}+\epsilon K B_+ .
\]
All bounds are congruenced onto the actual two-column source sides separately. Different rational tangents can be tried on the two sides. For a Hermitian matrix with outward component intervals, a usable exact conversion is \(\widehat M\pm\operatorname{diag}(\sum_j r_{1j},\dots,\sum_j r_{sj})\), where \(\widehat M\) is a Hermitian midpoint and \(r_{ij}\) rational upper bounds for entry residual magnitudes. Use certified complex magnitude bounds or sum of real and imaginary radii. This conversion applies before compression if cross source entries are correlated in the receipt; a sharper genuine positive form can be substituted.

## Buy the expensive masked read only if it can close the margin

1. Obtain the actual retained signed cross matrix from the original stencil with the proposed layer/cell omission, or a rigorous interval matching that retained observable. Separately obtain the unmasked baseline within-side Grams \(G_U,G_V\) and padded unmasked \(B_U,B_V\). Do not count fixed-field, \(\beta=4\log38\), separate-period-normalized, or graded data as those receipts. Measuring the full original cross matrix would itself give the sign, so the mask route is only worthwhile when the retained cross read is substantially cheaper or already available.
2. Take the optimistic \(D=0\). The exact one-padded completion then gives \(J\preceq G-B\), *sharp simultaneously* for all matrix directions in its abstract class, because \(EW=0\), \(J\preceq G-C^\dagger B^+C\preceq G-B\). To see attainability for any \(0\preceq B\preceq G\), take \(V=(B^{1/2},(G-B)^{1/2})^\mathsf T\), \(W\) its first-coordinate block, and the complementary projection for \(E\). For any later \(0\preceq D\preceq B\) the same projected abstract filter may set \(E\) to the \(B\)-normalized compression of \(D\) on the first block and identity on the second; then \(J=D+G-B\succeq G-B\). Hence the best possible sidewise universal wedge budget, with these exact unmasked data and no overlap read, is \(\Delta^0=\det G-\det B\) even if the future mask is proved perfectly zero. This is a feasibility screen for this proof route, not a lower bound on the physical loss. At interval precision, distinguish a screen failure for current envelopes from impossibility with exact data. If the sign margin is smaller than the optimistic loss test, adding a more accurate \(D\) will not rescue this sidewise bound without an extra intermediate \(C\), correlations between the two wedge sides, a different pad length, or a different cut.
3. Otherwise choose the tangent and mask polynomial degree by the actual retained margin. Write \(M(\epsilon)=M_0+K\epsilon B_+\) and \(S=G_+-M_0\succeq0\). Within the region \(K\epsilon B_+\preceq S\), the exact error-budget curve is
\[
 {\cal A}(G_+,M(\epsilon))
 ={\cal A}(G_+,M_0)+K\epsilon\,\operatorname{tr}(\operatorname{adj}S\,B_+)
          -(K\epsilon)^2\det B_+ .
\]
This curve is nondecreasing before saturation. If the outward retained numerator satisfies \(\widetilde P\le -m<0\), the cheap monotone sign test is \({\cal A}_U(\epsilon){\cal A}_V(\epsilon)<m^2\). Solve the two small PSD inequalities and this low-degree product test by rational bisection, or conservatively drop the negative quadratics. Allocate part of the same budget to integration uncertainty and part to the polynomial event enclosure, rather than choosing the degree from a nominal \(\epsilon\) against a bare reference. Repeat separately with lower retained margin for positive \(\widehat\delta\), if required; these are not one interchangeable sign.
4. Only then read the true native padded masked data. If uncertain, lower confidence intervals for \(B\) and upper for \(D\) tighten in opposite directions. For example the solely synthetic \(G_+=\operatorname{diag}(1.05,1.05)\), \(M=\operatorname{diag}(0.1,0)\) gives \({\cal A}=0.105\), not the \(0.295\) obtained by substituting \(G_-=\operatorname{diag}(0.95,0.95)\) into the retained determinant.

The companion checker independently verifies the adjugate identity, monotonic envelope, blank-mask sharpness, and rational polynomial budget. This is a protocol for obtaining the required actual original trace data, not an estimate of the unrestricted signed Ward numerator at any cutoff.
