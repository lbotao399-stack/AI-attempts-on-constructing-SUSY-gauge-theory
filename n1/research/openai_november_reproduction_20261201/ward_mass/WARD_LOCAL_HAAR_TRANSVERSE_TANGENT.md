# A one-link Ward tangent has a transverse dipole as well as a staple response

Use the exact conditional SU(2) Haar integral in the **pure Wilson integration anchor** of [the signed two-history flow](WARD_HARD_SHELL_PROJECTED_TWO_HISTORY_FLOW.md). Fix the exterior and rotate the staple axis to the first quaternion coordinate. Write \(U=(x,\sqrt{1-x^2}\,n)\), \(n\in S^2\), \(-1\le x\le1\). For staple strength \(\kappa\), the law of \(x\) is proportional to \(e^{\kappa x}\sqrt{1-x^2}\), and the angular law is uniform. A complete undivided Pfaffian source or its projected Ward influence \(p(U)\) is an ordinary polynomial at fixed exterior; it need not be nonnegative. Every formula below applies through Pfaffian zeros.

Put \(y=1-x\). For \(\kappa\ge1\),
\[
 \mathbb E y^j\le (3/2)_j\,\kappa^{-j}.
\]
In fact the density relative to a gamma law with shape \(3/2\) and rate \(\kappa\) has decreasing factor \(\sqrt{(1-y/2)_+}\). An increasing test has nonpositive covariance with that factor. Also \(\mathbb E y\ge c/\kappa\) and \(\operatorname{Var}x\ge c/\kappa^2\): under the gamma law the intervals \(\kappa y\in[1/8,1/4]\) and \([1/2,3/4]\) have fixed positive probability, the tilt factor is uniformly positive on them and its expectation is at most one. Use the two-copy variance identity. These constants require no smoothness or sign of \(p\).

For an individual incident plaquette, its link-dependent half trace is a linear quaternion functional
\[
 F(U)=a_0 x+\sqrt{1-x^2}\,a_\perp\cdot n
\]
with coefficient fixed by the other links (include the orientation inverse in the coefficient). Define
\[
 z(x)=\mathbb E_n p(x,\sqrt{1-x^2}n),\qquad
 b(x)=\frac{\mathbb E_n[(a_\perp\cdot n)p(x,\sqrt{1-x^2}n)]}{\sqrt{1-x^2}}.
\]
Both extend as polynomials to \([-1,1]\) by reflection parity of the transverse monomials. In particular \(b(1)=a_\perp\cdot\nabla_\perp p(1,0)/3\), the intrinsic tangent derivative at the staple pole, because \(\mathbb E n_i n_j=\delta_{ij}/3\). The exact conditional tangent is
\[
 \operatorname{Cov}(p,F)
 =a_0\operatorname{Cov}(z,x)+\mathbb E[(1-x^2)b(x)] .
\]
This decomposition holds for any relative plaquette orientation, through all physical zeros; no Pfaffian sign has been discarded. Spherical moments are rational and the angular projection can be checked coefficientwise on the original cofactor polynomial.

A deterministic finite-\(\kappa\) enclosure is
\[
 \left|\operatorname{Cov}(p,F)
 -a_0z'(1)\operatorname{Var}x-2b(1)\mathbb E y\right|
 \le \frac{75}{8\kappa^3}|a_0|\|z''\|_\infty
    +\frac{15}{4\kappa^2}(|b(1)|+2\|b'\|_\infty).
\]
For the first remainder, the Taylor error in \(z(1-y)\) is at most \(\|z''\|_\infty y^2/2\); its covariance with \(x\) is bounded by \(\|z''\|_\infty(\mathbb E y^3+\mathbb E y^2\mathbb E y)/2\). For the second, use \(|(2y-y^2)b(1-y)-2yb(1)|\le (|b(1)|+2\|b'\|_\infty)y^2\). Thus the generic transverse response is order \(\kappa^{-1}\), whereas the staple-aligned term is order \(\kappa^{-2}\) at fixed coefficient bounds. For variation of a **common staple multiplier**, the incident-plaquette transverse coefficients cancel exactly because their weighted sum is by definition the staple axis. Spatially differential plaquette coefficients need not enjoy that cancellation. Treating all plaquettes as radial would remove the leading term. The covariance with \(1-F\) carries the opposite sign. For example, take both \(p\) and \(F\) to be one transverse coordinate: \(z=0\) identically, but the exact covariance is \(\mathbb E(1-x^2)/3\), strictly positive and of order \(\kappa^{-1}\). No estimate of the zonal cofactor can see this term.

Any use in a cutoff-uniform Ward shell proof still needs native coefficient norms and conditional exterior covariance at the signed determinant scale. Where the staple vanishes use the exact Haar projection, not this large-\(\kappa\) bound. The adjacent polynomial replay verifies 8,196 exact angular-projection identities; it does not evaluate the physical coefficient norms.

## Evaluate both leading tangents with the existing circle extractor

At a fixed exterior take any orthonormal tangent triple \(e_i\) at the staple pole \(n\), and set \(p_i(\theta)=p(n\cos\theta+e_i\sin\theta)\). For the degree-26 native row family, each is a trigonometric polynomial of that degree. The existing [one-link circle extractor](WARD_NATIVE_ONE_LINK_CIRCLE_EXTRACTION.md) therefore gives exact \(p_i'(0)=\sum_k ik\widehat p_{i,k}\) and \(p_i''(0)=-\sum_k k^2\widehat p_{i,k}\), including at zeros. Intrinsic differentiation gives
\[
 z'(1)=-\tfrac13\sum_i p_i''(0),\qquad
 b(1)=\tfrac13\sum_i(a_\perp\cdot e_i)p_i'(0).
\]
Thus both principal coefficients require at most 157 distinct cofactor evaluations (53 per circle with a shared pole), not a three-dimensional sphere quadrature. Exact interval evaluation is needed at general exterior links. This shortcuts leading coefficients only; rigorous finite-\(\kappa\) remainders require bounds on the other projected jets.
