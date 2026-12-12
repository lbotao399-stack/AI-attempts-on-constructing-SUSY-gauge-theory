# X3: a native high-sector recurrence for actual localized modes

Draft structural estimate on the original mass-independent overlap singular-square operator, not a localization theorem for its low spectrum. It uses the actual block-covariant row averages and a positive auxiliary high-sector inverse only inside an identity; no gauge law or eigenmode is replaced.

Write \(H=D^\dagger D\) at an admitted field. Choose the retained physical averages on disjoint bounded cells, with normalized covariant row map \(Q\) and isometric adjoint on retained rows. Then \(P=Q^\dagger Q\) is an orthogonal projection of fixed range and \(R=I-P\). Restrict here to a cell cover for which the existing covariant path Poincaré bound holds, on the row-complement as a whole. The existing shift-free local overlap coercivity \(H\succeq cL_U-C\operatorname{diag}(\widetilde\epsilon)\), combined with the cell Poincaré bound, gives
\[
 RHR\succeq \gamma R-C R\operatorname{diag}(\widetilde\epsilon)R
\]
for fixed \(\gamma>0\). The cutoff-independent defect envelope \(\widetilde\epsilon\) is nonnegative and bounded on the collar. Set \(\mathcal B=\{x:\widetilde\epsilon(x)>\gamma/(2C)\}\), and \(K_{\mathcal B}=a R1_{\mathcal B}R\) with \(a\) sufficiently large depending only on the admitted envelope. Then
\[
 T=RHR+K_{\mathcal B}+P\ \succeq\ \gamma_0 I
\]
with fixed \(\gamma_0>0\). All terms, including \(K_{\mathcal B}\), are uniformly exponentially local; the indicator is multiplied on both sides by fixed-range \(R\).

For any original eigenpair \(H\psi=\lambda\psi\) with \(\lambda\le\gamma_0/2\), projecting the eigenvector equation gives the exact reconstruction
\[
 R\psi=(T-\lambda I)^{-1}\left[K_{\mathcal B}R\psi-RHP\,P\psi\right].
\]
The inverse is uniformly exponentially local. For example, conjugating by a small exponential of the 1-Lipschitz distance to any region changes \(T\) by norm \(O(\eta)\) via the uniform kernel envelope and the lattice sum; choose \(\eta\) smaller than the gap margin, use the resolvent identity, then take region-to-region matrix elements. Products with fixed-range \(R\) and exponentially local \(H\) retain this estimate, after allowing a smaller decay exponent. This makes the two genuine sources explicit: high fluctuation at defect sites, and the actual coarse eigenvector amplitudes.

For a chosen center \(z\), any \(L\) larger than the fixed cell diameter therefore gives a cutoff-uniform tail bound of the form
\[
 \|1_{\{d(\cdot,z)>L\}}R\psi\|
 \le C e^{-c L}\|\psi\|
   +C\|1_{\mathcal B\cap\{d(\cdot,z)>L/2\}}R\psi\|
   +C\|1_{\{d(\cdot,z)>L/2\}}P\psi\| .
\]
The proof splits each input at distance \(L/2\) and pays the near contributions by the actual resolvent distance estimate. In particular, localized tail energy for both marked inputs propagates to the high fluctuation. The expected density of \(\mathcal B\) is \(O(\beta^{-1})\) whenever the established original-law squared curvature convolution moment applies, by summing the fixed threshold Markov bound. That expectation alone does not localize the defect projection of a particular eigenvector, does not control the coarse source, and does not supply the fractional mode budget. It gives a source-specific target that a true next-scale or component argument would have to close.
