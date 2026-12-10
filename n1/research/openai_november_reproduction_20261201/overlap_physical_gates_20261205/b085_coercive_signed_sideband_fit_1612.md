# B08.5: signed sideband returns from a coercive residual fit

At one actual admitted native history let \(H=Q A Q|_{\mathrm{ran}Q}\) be the hard Hermitian overlap block, with \(|H|\ge u>0\). Let \(Y=[Z_+,Z_-]\) collect the actual weighted sideband sources, including any prescribed mark factors. The exact mixed and diagonal hard returns are blocks of \(G=Y^*H^{-1}Y\). Compressing \(H\) to a trial span can produce small spurious compressed eigenvalues by cancellation between positive and negative sectors. The following fit never inverts that signed compression.

For any genuine trial \(L\) with columns in \(\mathrm{ran}Q\), set \(E=Y-HL\) and compute the Hermitian matrix
\[
 \widehat G=L^*Y+Y^*L-L^*HL .
\]
Then exactly \(G-\widehat G=E^*H^{-1}E\), by expansion. In particular, as a matrix inequality on the stacked source coordinates,
\[
 -u^{-1} E^*E\ \preceq\ G-\widehat G\ \preceq\ u^{-1}E^*E .
\]
One can plug this same error matrix into a phase-mixed real sideband profile by a congruence on the stacked coordinates. A separately chosen fit for each diagonal entry is not required and would not certify the mixed terms.

For a trial subspace with isometric columns \(F\subset\mathrm{ran}Q\), the exact least-residual fit is
\(L=F(F^*H^2F)^{-1}F^*HY\).
Here \(F^*H^2F\succeq u^2 I\), as opposed to the potentially singular \(F^*HF\). The residual is \(E=(I-\Pi_{\mathrm{ran}(HF)})Y\), which can be tested in the original clock-weighted source norm. A fit with \(\|E\|\le\varepsilon\) certifies each return to operator error \(\varepsilon^2/u\), even if \(Y^*HY\) or the signed trial compression is singular. The actual direct term of the Taylor expansion must still be used before inferring a chiral phase margin.

For instance, the hard filter from 12:42 supplies the exact admissible \(L=f_\ell(H)Y\) and \(E=q_\ell(H^2)Y\). The residual Gram can be calculated via the actual hard spectral measure of the sources, without bounding every eigenvector. More generally for cutoff \(v\ge u\), if \(|q_\ell(s^2)|\le M\) on \([u,v]\) and \(\le\varepsilon_v\) on \([v,1]\), then
\[
 E^*E\preceq M^2Y^*1_{[u,v)}(|H|)Y+\varepsilon_v^2Y^*Y .
\]
Concretely, use the same Chebyshev formula with design edge \(v\le1/2\) instead of \(u\). It has \(M=1\) on the low interval and \(\varepsilon_v\le2e^{-2\ell v}\) above \(v\). Thus the return uncertainty is bounded by \(u^{-1}[Y^*1_{[u,v)}(|H|)Y+4e^{-4\ell v}Y^*Y]\) even when \(\ell\) is of order \(v^{-1}\) rather than \(u^{-1}\). A short fit can therefore be adequate if the problematic near-hard-edge band actually carries little weighted source mass. Do not replace this by a total eigenvalue count, and do not treat \(Q\) as a local projection when evaluating polynomial columns. This is a same-field a posteriori signed certificate; no typical small residual or native pressure bound is asserted and no scoring gate is passed.
