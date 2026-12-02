# Trimmed smooth Wick comparison with separated odd slots

This extends the [smooth positive proposal](smooth_graded_proposal.md) on its proved angular interval, not the critical strip. Write the clipping scale as \(b\), the smoothing threshold as \(u=b/4\), and \(E=\{p_m>0,\ \sigma_{\min}(D_m)\ge b/2\}\). Its probability and likelihood estimates give
\[
\mu_{S_k}(E^c)\le C e^{-c\beta^2},\qquad
\sup_E\left|\frac{Z_{S_k}p_m}{Z_m S_k}-1\right|\le C e^{-c\beta^2}
\]
with the source's choice of \(k\). Normalize the exact signed estimator as \(X_R=Z_{S_k}p_R/(Z_m S_k)\). The proposed comparator is \(Y_R=\mathbf 1_E\operatorname{Pf}(R G_{\rm reg} C^{-1} R^T)\); it is zero on \(E^c\).

**Weighted bound.** Let \(\alpha=\log(1+b/32)\). For either Wilson matrix \(D_m,D_m^\dagger\), conjugation by \(e^{\alpha d(\cdot,B)}\) for any set \(B\) costs at most \(4(e^\alpha-1)=b/8\) in norm. In each axis the opposite Wilson hops act on orthogonal spin projectors, each with coefficient change at most \(e^\alpha-1\); the AP seam changes only phases. The perturbed inverses on \(E\) have norm at most \(8/(3b)\). If \(J=u^2(D_mD_m^\dagger)^{-1}\), the conjugated \(J\) has norm at most \(4/9\). The identity \(G_{\rm reg}=D_m^{-1}(I+J^k)^{-1}\) and a Neumann series bound the weighted norm of the covariance difference by
\[
\frac{8}{3b}\frac{(4/9)^k}{1-(4/9)^k}.
\]
Multiplication by local \(C^{-1}\) preserves the weighted bound. Thus every original, regularized, or difference contraction between supports at distance \(d\) includes \(e^{-\alpha d}\); the difference has the additional geometric factor.

**Fixed source degree.** For \(2\ell\) rows in groups at mutual distance at least \(d\), with \(2h\) odd groups, every perfect matching has at least \(h\) cross-group edges. Telescoping each product of \(\ell\) contractions preserves all of those edges, whether or not the changed factor is one of them. Thus on \(E\) the difference between the two Wick polynomials is bounded by \(C_\ell b^{-\ell}(\prod_i\|r_i\|)(4/9)^k e^{-\alpha h d}\); the likelihood correction on \(E\) has the same separation bound with \(C e^{-c\beta^2}\) instead of \((4/9)^k\). On \(E^c\), \(Y_R=0\). Apply [all-field clipped cofactor locality](physical_clipped_source_locality.md) with clipping threshold \(u\), use \(H_u\le S_k\), and charge to \(\mu_{S_k}(E^c)\). Taking the lesser decay constant gives a deterministic envelope \(M_R=C_\ell b^{-\ell}(\prod_i\|r_i\|) e^{-c_0 b h d}\) with
\[
\mathbb E|X_R-Y_R|\le M_R[C e^{-c\beta^2}+C_\ell(4/9)^k].
\]
The same argument pointwise bounds both estimators by \(M_R\) after enlarging constants. Independent histories give
\[
\mathbb E|X_R X_{R'}-Y_R Y_{R'}|
\le M_R M_{R'}\, O_\ell(e^{-c\beta^2}+(4/9)^k)
\]
by telescoping. Original source sums and finite contacts can be kept term by term with their actual separations, assigning \(h=0\) wherever a term has no separated odd slots. This preserves exponential separation in the odd terms at original thermal clocks. It is control relative to a deterministic envelope, not to the actual interacting signal or signed numerator.

The gap restriction on the comparator is substantive: the spectral filter of the Hermitian dilation has complex poles solving \(z^{2k}+u^{2k}=0\); the closest pole height is \(u\sin(\pi/(2k))\). Resolvent bounds based solely on that height lose the decay scale on exceptional fields. No critical-trajectory or ledger conclusion follows.
