# Stereographic signed force criterion for loop centering

Use the positive-mass sea in [the native loop relation](RG_NATIVE_STAPLE_LOOP_RELATION.md). Let \(H=x_0+i x\cdot\sigma\) be the loop holonomy. For a simple oriented loop, use Haar-divergence-free transported link derivatives \(X_i\) that act on \(H\) as left multiplication by \(i\sigma_i\). Such a derivative can be built on any single edge using its preceding loop product, which is independent of that edge; use inversion for a backwards edge. Averaging over \(\ell\) possible edge placements with factor \(1/\ell\) keeps the same action on \(H\) and controls the per-link positive-Pfaffian response by the original linkwise estimate. Put \(B_i^W=X_i(\beta S_W)\), \(B_i^{\rm Pf}=X_i\log\operatorname{Pf}\). All expectations below are in the unchanged sea.

Set \(f_i(H)=x_i/(1+x_0)\). The identities \(\sum_iX_i f_i=2-1/(1+x_0)\) and \(f\cdot x=1-x_0\) follow from \(X_i x_i=x_0,\ X_i x_0=-x_i\). If the holonomy marginal density has a finite Haar cap \(M\), the singularities of \(f\) and \(Xf\) near \(-I\) are integrable in dimension three. A smooth cutoff at radius \(\varepsilon\) contributes \(O(M\varepsilon)\) in the integration-by-parts limit. Haar radial volume and \(\Pr(|f|>u)\le\min(1,CM/u^3)\) give \(E|f|\le C M^{1/3}\).

For any chosen deterministic \(\lambda>0\) define \(R=B^W-\lambda x\). Haar integration by parts in the native positive weight gives
\[
\lambda\mathbb E(1-x_0)
=\mathbb E\!\left[2-\frac1{1+x_0}\right]-\mathbb E[f\cdot R]+\mathbb E[f\cdot B^{\rm Pf}]
\le \tfrac32-\mathbb E[f\cdot R]+C M^{1/3}.
\]
Thus if the holonomy density cap on the native family is \(M=O((1+\sqrt{\beta/\ell})^3)\), a signed residual lower bound \(\mathbb E[f\cdot R]\ge-o(\beta/\ell)\) at \(\lambda\asymp \beta/\ell\to\infty\) suffices for centering, without a separate near-\(-I\) branch assumption. The argument does not estimate this Wilson residual or infer signed correlation from a force variance bound. The density cap is an input, and cannot be replaced by a conditional cap only on good exteriors without checking the bad-exterior contribution to the singular observable.
