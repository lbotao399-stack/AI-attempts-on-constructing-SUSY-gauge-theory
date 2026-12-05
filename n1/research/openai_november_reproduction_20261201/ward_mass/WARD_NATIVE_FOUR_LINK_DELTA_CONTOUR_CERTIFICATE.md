# Native four-link same-mass determinant certificate by rational contour interpolation

Retain the original four integrated links, Wilson weights, actual AP current at \(N=36\), and all raw oriented cofactor/source rows with the old source placement. Write \(I_j(m)=E_W F_j(m,U)\) in the common free-sea units. In particular
\[
 P(m)=2(I_1 I_2-I_0I_3),\qquad
 \widehat\delta(m)=-2(I_4I_1+I_5 I_0).
\]
This packet can prove a determinant margin **throughout** a target bracket from a finite collection of original exact physical mass replays. Positive endpoint values of \(\widehat\delta\) are not used as an interval bound. A margin is not claimed until the exact checker accepts a full native dataset. No other exterior link or cutoff is integrated here.

## Uniform analytic raw source bound using the actual lattice momentum average

Let the target center \(c\in[-.003,-.0028]\) and use the complex disk radius \(R=.08\). At actual free lattice momentum \(p\), including the temporal AP momentum, the real anchor matrix is normal:
\[
 D_0(c,p)= W(p)+i\gamma\cdot \sin p,\qquad
 W(p)=c+\sum_\mu(1-\cos p_\mu),\quad
 \sigma_p=\sqrt{W(p)^2+\sum_\mu\sin^2p_\mu}.
\]
Both analytic numerator orientations \(D_0(c,p)+(m-c)I\) and \(D_0(c,p)^\dagger+(m-c)I\) have inverse norm at most \((\sigma_p-R)^{-1}\). The scalar factor is the product of these analytic commuting factors' inverses and has magnitude at most \((\sigma_p-R)^{-2}\). Do not use the genuine Hermitian conjugate at complex \(m\). A directed calculation on the physical momenta, with the 3 spatial (19 nodes each) and 1 temporal (18 nodes) reflection multiplicities, verifies over this entire center interval
\[
 \min_p(\sigma_p-R)>.00715,\quad
 N^{-4}\sum_p(\sigma_p-R)^{-1}<.28,\quad
 N^{-4}\sum_p(\sigma_p-R)^{-2}<.12.
\]
It uses only rational directed arithmetic for $\pi$, sine/cosine, square roots, and inverses; the displayed up-rounded bounds are what the proof uses, not numerical precision from Float64.

Every free two-spin site block in the original reader thus has norm at most .28, by taking Fourier absolute values before summing. This is the actual two-spin block of the free Wilson propagator: in a basis \( \gamma_0=\sigma_3\otimes I,\ \gamma_1=\sigma_1\otimes I\), the other spatial sine terms vanish by reflection at the zero transverse spatial displacement. The two remaining spin blocks coincide. Its entries are precisely \(a\pm b\) and \(g_1\) in the original runner. The physical transverse scalar factor has magnitude at most \(2(.12)=.24\) since \(s_2^2+s_3^2\le2\). The 8-endpoint block is bounded by \(8(.28)\) since each site block has this same uniform op norm.

In the spin-compressed implementation the native matrix is \(M=I+K\) with
\[
 K=-E_\eta G P E_\eta^\top \operatorname{diag}(R_{\rm adj}^{\pm}-I).
\]
Here \(E_\eta\) uses at each site the norm-one selector \((1,\eta_i)/\sqrt2\), \(P\) swaps the two endpoints on every active bond, and \(G\) is the free selected spin-color Green matrix. The two \(\sqrt2\) factors exactly absorb the \(1/2\) in the oriented projector of the reader. Consequently \(\|K\|\le 8(.28)\cdot2=4.48\) and \(\operatorname{rank}K\le16\), because there are 8 oriented 3-color blocks each of rank at most 2. For a rank-\(r\) correction to identity, the min–max characterization of singular values on \(\ker K\) gives \(s_{r+1}(M)\le1\); all other singular values are bounded by \(1+\|K\|\). Therefore both \(|\det M|\) and \(\|\operatorname{adj} M\|\) are at most \(5.48^{16}\) even at a zero of the interacting determinant.

For clarity, a componentwise budget for the unchanged source dictionary:
* \(tv\) electric entries are \(\le.56\) and magnetic entries are \(\le.48\): use the two free spin components, the \(1/2\) projector, \(\|R-I\|\le2\), and the single nonzero \(2\,\mathrm{transverse}\) projection. The final bottom-row component sums over two source endpoints and three color coordinates and is bounded by 4, so its norm is \(<20\).
* A compressed electric source RHS has each entry \(\le4(.28)=1.12\). A magnetic RHS has each entry at most \(4(.24)=.96\) after summing the two source endpoints (only one spin component contributes). Bounding both by 2 gives norm \(<10\).
* \(|w|=|4+m-\sum_i\cos p_i|<8\). The normalized neutral free source entry is at most 40: the terms \(a=wH-(H_{t+1}+H_{t-1})/2\) and \(b=(H_{t-1}-H_{t+1})/2\) give \(|a\pm b|\le1.2\), even at complex mass. The neutral factors are bounded by \(np\le4,mr\le8\); the final factor is at most 4 and the source vector pairing \(|u\cdot v|\le1\).
* Every elementary signed term is an undivided block determinant \( \mathrm{fac}\,[\mathrm{free}\det M-t\,\operatorname{adj}(M)b]\), with \(|\mathrm{fac}|\le1/(8N^4)\). There are at most 12 signed terms (and coefficients of absolute value at most one) for any returned row. Thus each full raw source mark obeys
\[
 |F_j(m,U)|\le12\,(40+20\cdot10)\,5.48^{16}/(8\cdot36^4)<10^9,\qquad 0\le j\le5.
\]
This bound is uniform on the **full physical four-link support**, not merely on interpolation nodes. The function is holomorphic there including possible interacting zeros, by the same bordered polynomial factorization and the nonzero free normalization. Its actual Wilson conditional has positive probability weight independent of \(m\); consequently \(I_j\) is holomorphic with the same bound \(M_*=10^9\). The vacuum row has bound \(5.48^{16}<10^{12}\).

## Arbitrary-node interpolation and actual sign exclusion

Take any set of distinct **real rational** native mass nodes \(m_i\) inside the disk, with exact outward data for each physical row (including the complete 12 radial/angular cases). These need not be evenly spaced, and need not lie in the target bracket \([a,b]\), where \(c=(a+b)/2\), \(h=(b-a)/2\). For the interpolation polynomial \(p_j\) on those nodes, the standard residue identity on the circle \(|z-c|=R\) gives
\[
 \sup_{m\in[a,b]} |I_j(m)-p_j(m)|
 \le \frac{M_*R}{R-h}
 \frac{\sup_{m\in[a,b]}|\prod_i(m-m_i)|}{\prod_i(R-|m_i-c|)}.
\]
Indeed the integrand for the error is \(I_j(z)\prod_i(m-m_i)/[(z-m)\prod_i(z-m_i)]\), which has the original value residue and the negatives of each Lagrange term. In particular the numerator is bounded by \(\prod_i\max\{|a-m_i|,|b-m_i|\}\); one may take the minimum with an exact Bernstein bound for the explicit nodal polynomial. The dependence on each actual node distance is important. Negative Lagrange weights are not quadrature probabilities.

Compute the Bernstein coefficient vectors of each exact rational Lagrange polynomial in \((m-a)/(b-a)\), and form the corresponding intervals from the native sampled row intervals. Convexity of the Bernstein basis on \([a,b]\) bounds each entire interpolant by the extrema of its coefficient bins. After subtracting the independent contour remainder from the lower bins for \(I_0,-I_1,I_4,-I_5\), let the resulting four bounds be \(L_0,L_1,L_4,L_5\). If they are all positive then
\[
 \widehat\delta(m)\ge 2(L_4L_1+L_5L_0)>0\qquad (a\le m\le b).
\]
The checker requires separately measured opposite strict \(P\) endpoint signs at \(a,b\). Continuity then gives at least one common conditional root with genuine nonzero determinant. For normalization by the actual conditional absolute weight \(A=\sum\lambda_j|F_j|\), the denominator \((E_W A)^2\) is strictly positive (the all-identity vacuum is one, in the same free-sea units, and the Wilson law has full support), and it is finite. If an explicit normalized lower bound is needed, divide the displayed margin by \((10^9\sum_{j\le5}\lambda_j+10^{12}\lambda_6)^2\). This does not replace the actual absolute mean by the vacuum.

The exact native aggregator validates all 12 distinct recorded cases per mass, their outward weighted rows and weight normalization; it then executes arbitrary-node contour/Bernstein arithmetic using only BigInt rational intervals. A separate synthetic multiple-node test exercises the exact checker but is not physical evidence. The operator and Cauchy arguments are analytic and do not infer positivity from numeric samples without the remainder calculus.
