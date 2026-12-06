# Ward: symmetry of the actual chart law screens one jet but not a correlated pair

Use the true regular fixed finite overlap chart with flat identity AP exterior, and physical positive oriented Pfaffian × Wilson–Haar × positive collar restricted to a full patch domain (not to a pointwise inversion-fixed family). Assume the patch and integration domain are stable under full coordinate inversion \(\iota:U_{x,\mu}\mapsto U_{-x-\hat\mu,\mu}^{-1}\), and the collar is even. Let \(X\) be any bounded, regular inversion-equivariant native tangent field: \(X(\iota U)=\iota_* X(U)\). Define the exact doubly dressed \(J_X(U)\) to be the spin–color matrix of full constant contraction of \(\partial_X T(U)\), where \(T=\Delta(1+S_0\Delta)^{-1}\), as in the 21:42 note. At infinite flat exterior mass zero, the native GW relation implies \(\{J_X(U),\gamma_5\}=0\) for every U, whether or not it is inversion-fixed. Covariance implies \(J_X(\iota U)=\gamma_5 J_X(U)\gamma_5=-J_X(U)\). The actual positive chart law is invariant (native Pfaffian absolute value via determinant covariance, and positive orientation throughout the regular chart). Consequently the infinite localized jet cancels under every finite-cutoff native chart law with any inversion-even scalar amplitude \(a(U)\):
\[
 \mathbb E_{N,m}[a(U)J^\infty_{X,0}(U)]=0 .
\]
No infinite-volume gauge measure is needed. Uniform localized comparison from 21:42 gives
\[
 \big\|\mathbb E_{N,m}[a(U)J^N_{X,m}(U)]\big\|\le
 C(N^{-3}+|m|)\mathbb E_{N,m}|a|.
\]
The corresponding averaged actual anchored matrix can be split into neutral pieces and this small constant contraction. A cycle truly linear in this averaged mark with deterministic free lines (and any inversion-even scalar factors already kept in \(a\)) therefore has bounded absolute marginal four-cycle norm, with unscreened residual \(O((N^{-3}+|m|)\log N)\), assuming bounded moments of \(a\). This does not permit factoring an average of correlated gauge-dependent matrix insertions. The same symmetry can apply to local action-score covariance terms if their scalar scores and system are inversion-even.

**A genuine pair of unscreened jets survives.** Take two mirrored disjoint parallel spatial links with *disjoint touching plaquettes*, all other links fixed at identity. Use a small symmetric product box in their log coordinates \(u,v\in\mathbb R^3\), \(T_a=-i\sigma_a/2\); then \(\iota(u,v)=(-v,-u)\). The radial field \(X=u\cdot\partial_u+v\cdot\partial_v\) is inversion-equivariant, generally not tangent to the gauge orbit, and \(S_W=6(1-\cos(|u|/2))+6(1-\cos(|v|/2))\) has Hessian \(h I_6\), \(h=3/2\) in the original normalization. At the origin the translated one-link kinetic vertices coincide at zero momentum, \(\gamma_\mu\otimes \operatorname{ad}T_a/(2M)\). Pick a complex-linear spin–color functional \(\ell\) normalized to return one on the \(a=3\) vertex and zero on the other two. The native anchored Taylor expansion gives
\[
 \ell J^\infty_{X,0}(u,v)=u_3+v_3+O(|(u,v)|^2).
\]
The exact normalized Pfaffian–Wilson–Haar chart Laplace estimate from 20:42 gives variance \(2/(\beta h)+O(\beta^{-2})\) of the linear test (its mean contributes at most \(O(\beta^{-2})\)); for its cross with the quadratic Taylor jet, use the signed cubic moment \(O(\beta^{-2})\), not the third absolute moment. The remaining terms are bounded by the fourth absolute moment. Consequently on the actual AP chart,
\[
 \mathbb E_{N,m}[(\ell J^N_{X,m})^2]
 =\frac{4}{3\beta}+O(\beta^{-2}+N^{-3}+|m|).
\]
For \(\beta=4\log N,\ |m|\lesssim N^{-1}\) this is nonzero. This proves a genuinely correlated pair retains soft zero-jet weight after inversion averaging even though the one-point average screens. It does not by itself prove a nonzero full Ward cycle: the other tensors and signed denominator may cancel. No ambient theorem or score.