# Two-petal Wilson loop: native conditional expansion keeping the Pfaffian mixed response

Use the original oriented, locally marked AP Pfaffian \(p\) on an all-completion strict near-pole positive chart, as in RG_NATIVE_PIVOT_EQUIPARTITION.md and RG_NATIVE_EXTERIOR_STAPLE_MISMATCH.md. Pick any two different Wilson staples \(S_i,S_j\) of the same pivot in direction \(\mu\), and vary only their middle links \(u,v\) in direction \(\mu\). Their spatial starting points have two different displacements among \(\{\pm e_\nu:\nu\ne\mu\}\) and therefore transverse Manhattan distance two. They do not share a Wilson plaquette at admissible period \(N\ge36\); no other link, including the original pivot, is varied. Consequently the Wilson action on these two links, conditional on all remaining links \(b\), is \(\exp(k_1 a\cdot u+k_2 c\cdot v)\) up to an exterior-dependent constant, with \(a,c\in S^3\) the two normalized staple anchors and original stiffnesses \(k_l=\beta r_l\), \(r_l\ge r_0>0\). These assumptions are on the actual common chart, not consequences of selecting one convenient completion. The original native conditional law on this full two-link fiber is the product Wilson law tilted by \(p(u,v)\), not the product Wilson law alone.

The unnormalized pair observable \(H=\tfrac12\Re\operatorname{tr} S_i S_j^\dagger\) is exactly \(L(u,v)\), for a real bilinear form \(L\) whose matrix is orthogonal: left and right unit quaternion multiplications (and, if an orientation convention requires it, conjugation) are isometries. Change coordinates by rotations to identify \(a,c\) with north poles. Split
\[
 H=L(a,c)+L(u-a,c)+L(a,v-c)+C(u,v),\qquad C=L(u-a,v-c).
\]
This is an identity on the entire fiber. In particular \(C(a,v)=C(u,c)=0\) exactly; the absence of degree-one interaction below does not assume small angles in the integration.

Write \(\nabla_l,\Delta_l\) for the unit-sphere operators on the two links. For the normalized undressed Wilson radial operator \(\mathcal E_i\) and anchor evaluation \(e_i\), the uniform estimate
\[
 \mathcal E_i f=e_i f+(2k_i)^{-1}e_i\Delta_i f+O(k_i^{-2}\|f\|_{C^4})
\]
follows in geodesic coordinates \(u=\cos t\,a+\sin t\,n\): angular odd terms vanish, \(\mathbb E t^2=3/k_i+O(k_i^{-2})\), and \(\mathbb E t^4=O(k_i^{-2})\) from the exact Haar density in \(z=1-\cos t\), proportional to \(e^{-k_i z}z^{1/2}(2-z)^{1/2}\). Smooth cutoff near the antipode has exponential error; the estimate holds for functions valued in a continuously differentiable second-link parameter. Thus the two radial formulas multiply with control by mixed derivative norm \(C^{4,4}\), before applying the actual Pfaffian tilt. Put \(p_0=p(a,c)\). On the specified all-completion chart the derivatives of \(p/p_0\) of any fixed order in \(u,v\) are bounded uniformly: the inverse compressed to the union of the two link endpoint sets is bounded by the actual covariant 4d onsite Green estimate, and all link perturbations have bounded rank. Ratios are positive and bounded above and below by the finite integrated gradients of \(\log p\).

For the full pair one obtains
\[
 \mathbf E_p[H\mid b]
 =L(a,c)+\sum_{l=1}^2 k_l^{-1}
 \left(\tfrac12\Delta_l H+\nabla_l H\cdot\nabla_l\log p\right)_0+O(\beta^{-2}).
\]
The pure radial normalization cancels \(H_0\Delta_l p/(2p_0)\). Onsite mass differentiation is taken at the original anchored finite-volume bare source, keeping Wilson anchors and the chart criterion at the base point. It differentiates the **entire normalized conditional expectation** and therefore gives the exact conditional connected observable \(\operatorname{Cov}_p(f_x,H\mid b)\), \(f_x=\partial_x\log p\). With \(\mathcal A^*=\sup_{u,v}\|E_{uv}^\dagger G E_x\|_{\rm HS}\|E_x^\dagger G E_{uv}\|_{\rm HS}\), the differentiated estimate is
\[
 \operatorname{Cov}_p(f_x,H\mid b)
 =\sum_{l=1}^2 k_l^{-1}\big(\nabla_l H\cdot\nabla_l f_x\big)_0
   +O(\mathcal A^*\,\beta^{-2}).
\]
Indeed \(\partial_x(p/p_0)=(p/p_0)(f_x-f_{x,0})\). A product rule at any positive order in the link derivatives of \(f_x\) produces two original \(x\)-to-endpoint inverse blocks, with bounded compressed inverse factors between; at zero derivative the anchored difference has the same bound by integrating along the fiber. This ensures the differentiated mixed remainder has no large bare vacuum derivative. Each \(\|\nabla_l H_0\|\) is precisely \(\sqrt{1-L(a,c)^2}\), which is bounded by the true anchor staple chord. The latter has native \(L^p\) scale \(O_p(\beta^{-1/2})\) under the original one-face moments, using the triangle bound by the actual staple chord plus the two anchor deviations. This last fact alone is not a bound on its weighted correlation with \(\mathcal A^*\).

## Exact leading genuine two-petal interaction

Since \(Cp\) vanishes on either anchored face,
\((\mathcal E_1\mathcal E_2)(Cp)=(\mathcal E_1-e_1)(\mathcal E_2-e_2)(Cp)\) exactly. Dividing by the original two-link Pfaffian-tilted denominator gives
\[
 \mathbf E_p[C\mid b]=\frac{\mathcal K}{k_1k_2}+O(\beta^{-3}),\quad
 \mathcal K=\frac{1}{4p_0}(\Delta_1\Delta_2(Cp))_0 .
\]
In orthonormal tangent frames \(e_\alpha,f_\gamma\) at \(a,c\), let \(d_{1\alpha},d_{2\gamma}\) be derivatives of \(\log p\) and \(d_{12,\alpha\gamma}\) its mixed Hessian at the anchor. Then explicitly
\[
\begin{split}
 \mathcal K={}&\tfrac94 L(a,c)
 -\tfrac32 \sum_\alpha L(e_\alpha,c)d_{1\alpha}
 -\tfrac32 \sum_\gamma L(a,f_\gamma)d_{2\gamma}\\
 &+\sum_{\alpha,\gamma}L(e_\alpha,f_\gamma)
       (d_{12,\alpha\gamma}+d_{1\alpha}d_{2\gamma}).
\end{split}
\]
Both last contributions are genuine native Pfaffian terms. For example the two-link mixed Hessian of the mass-independent local Wilson Dirac operator is \(-\frac12\operatorname{Tr}(G D'_v G D'_u)\), with all orientation and AP seam signs present; \(D\) itself is separately linear in the adjoint links. No Pfaffian term is discarded because the pure Wilson action splits. The scalar coefficient and its fixed onsite mass derivative are gauge invariant even though the displayed tangent frames are not.

Onsite differentiation commutes with the above anchored Taylor expansions and gives
\[
 \operatorname{Cov}_p(f_x,C\mid b)
   = (k_1 k_2)^{-1}\partial_x\mathcal K
       +O(\mathcal A^*\,\beta^{-3}),\qquad
 |\partial_x\mathcal K|\le C\mathcal A^*.
\]
Using the same all-completion resolvent comparison on the union endpoints as for single links, \(\mathcal A^*\le C\mathcal A(u,v)\) for every completion: apply the ordered resolvent identities to the two rows/columns separately with the bounded compressed inverse and simultaneous rank-bounded perturbation. The weighted source bound and finite geometric overlap then give, for any bounded profile of such petal pairs whose two-link support is distance at least \(R\) from \(x\),
\[
 \sum_{\text{pairs}}\left|\mathbf E_g\operatorname{Cov}_p(f_x,C\mid b)\right|
 \ \le C\beta^{-3/2}e^{-cR/\beta},
\]
with \(\beta^{-5/2}\) at the same distance weight for the summed remainder. The estimate is for this two-link **conditional covariance**, on the original good chart; converting eligible whole-chart observed quantities to full signed ones needs the existing absolute omitted-cofactor budget, not a grid product measure. In the full law-of-total-covariance decomposition the exterior covariance of the anchored \(L(a,c)\), of the one-petal terms and of the predictable corrections remains. In particular these formulas do not bound the volume-wide connected paired-staple response or physical Ward sign. An independent exact monomial replay checks 17,664 sphere product and mixed Laplace coefficients.
