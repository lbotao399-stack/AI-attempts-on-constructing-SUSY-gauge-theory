# A volume-uniform weighted source radius on a fixed native conditional patch

Start with the exact Berezin translation and actual full Legendre signs of the preceding checkpoint. The source density, positive original conditional Pfaffian vacuum, actual local-frame fixed-width ternary map, flat AP exterior and fixed finite variable-link set \(S\) are unchanged. Here degree is no longer fixed. Constants may depend on width and patch, and the source radius below can shrink polynomially in \(\beta\); there is still no ambient gate claim.

Use the weighted exterior coefficient norm
\[
 \|P\|_{r,w}=\sum_I |P_I|\prod_{i\in I}\frac r{w_i}
\]
on ordered source monomials. It is submultiplicative because exterior products of overlapping index sets vanish and reordering has unit signs. Choose a slow patch weight \(\omega_i=e^{-a d(i,S)}\), with \(a>0\) sufficiently smaller than all deterministic patch exponents. The raw source factors in the free-amputated \(\xi\) coordinates are then bounded by \(\omega_i^4\) per exterior leg after weakening constants. The quadratic difference \(F_b-F_0=\widetilde W M\widetilde W\) can be arranged with \(\tilde w_i\le\omega_i^4\) as in the previous result. Both \(\sum\omega_i\) and \(\sum\omega_i^2\) are bounded in ambient volume.

Let \(A\ge1\) be a dimensionless upper bound for the raw flat-relative normalization \(1+p_0\int d\nu/Z\), so \(A\le C_{b,S}(2+\beta)^{C_{b,S}}\). For \(2q\) fine localized legs, the unit-polydisk Pfaffian Cauchy argument grows at most exponentially in \(q\): normalize each leg and take the sum of its \(q\) chosen skew rank-two updates, of total free-relative trace norm at most \(C q\). Then the determinant upper bound is \(p_0 e^{C(1+q)}\). This is uniform even when the original conditional path contains Pfaffian zeros. The linear exponent in the translated fine fields is a sum of commuting even terms \(\xi_i\ell_i(\chi)\), each squaring to zero; its exponential coefficient on a set of distinct indices is just their product with one ordering sign, not a factorial number of copies. Integrating eliminates all odd total degrees. Together with the source-only anchored quadratic exponential, this gives for the full normalized translated factor \(1+U\), after dividing off the exact free Gaussian,
\[
\|U\|_{r,\omega^2}\le C A r^2,\qquad
\|[U]_{\ge4}\|_{r,\omega^2}\le C A r^4
\]
for bounded sufficiently small \(r\), uniformly in the number of Grassmann coordinates. For example, the even linear coefficients are bounded by the even terms of \(\prod_i(1+C r\omega_i^2)\), and the quadratic source-only exponent has norm \(O(r^2)\) before exponentiation. When \(CA r^2\le1/2\), the exact nilpotent log \(W-W_{\rm free}=\log(1+U)\) has nonlinear connected part \(L=[\log(1+U)]_{\ge4}\) satisfying \(\|L\|_{r,\omega^2}\le C A^2 r^4\).

For the actual Legendre inverse, write \(B_0=C_c F_0\), \(B=C_c F_b\) and \(T=B_0^{-1} B B_0^{-T}\); the exact equation is \(\xi=G_0F_b\varphi-T\nabla^L L(\xi)\). The weight \(\Omega=\operatorname{diag}\omega\) gives \(\|\Omega T\Omega\|\le C\) by the free column bounds and the original inverse \(\|F_b\|\le2\), since \(T=-G_0 F_b G_0 C_c^{-1}\). Evaluate odd \(\xi_i\) in the finite Grassmann algebra of \(\varphi\) equipped with \(\|\cdot\|_{r_\varphi,\omega}\); use vector norm \(\sup_i\omega_i\|\xi_i\|\). A ball of radius \(r\) permits substitution in \(L\) in its radius-\(2r\) norm. Differentiating a monomial and telescoping two substitutions gives
\[
 \|\partial_i L(\xi)\|\le C A^2 r^3\omega_i^2,\qquad
 \|\partial_i L(\xi)-\partial_i L(\xi')\|\le C A^2 r^2\omega_i^2\|\xi-\xi'\|_{\omega,\infty}.
\]
The degree factors are absorbed by the unused radius factor \(2\); all derivatives are finite Grassmann left derivatives. More explicitly, replacing \(\|\xi_i\|\le r/\omega_i\) by \(r/\omega_i^2\) in the coefficient sum extracts \(\omega_i^2\) from the one derivative, and the second degree factor for differences costs another inverse radius. Multiplying by \(T\) retains a uniform vector bound since \(\omega_i\sum_j |T_{ij}|\omega_j^2\le\|\Omega T\Omega\|\sum_j\omega_j\).

The linear map has \(\|G_0F_b\varphi\|_{\omega,\infty}\le L_{\rm lin} r_\varphi\) with \(L_{\rm lin}\le C(2+\beta)^C\): use \(G_0F_b=I+G_0\widetilde W M\widetilde W\), \(\|G_0\widetilde W\|\le C\), and \(\sum_j\tilde w_j/\omega_j<\infty\). Pick \(r=c/A\) with fixed small \(c\), \(r_\varphi=r/(4L_{\rm lin})\). The exact odd inverse is a contraction on the vector ball (the nonlinear contribution is bounded by \(r/4\) and its Lipschitz constant by \(1/4\) after reducing \(c\)), and agrees coefficientwise with the formal terminating inverse because the nonlinear term starts cubic. Its nonlinear output \(\eta-B\varphi\) also satisfies \(\|(\eta-B\varphi)_i\|\le C(2+\beta)^C A^2 r^3\omega_i^2\): the output dressing is \(B B_0^{-T}=-C_c F_bG_0 C_c^{-1}\), and \(F_bG_0=I+\widetilde W M\widetilde W G_0\) preserves the faster output patch weight. Euler integration of \(\partial_\varphi^L\Gamma=\eta\) in each degree gives
\[
\|\Gamma_{\ge4}\|_{r_\varphi,\omega}
 \le \sum_i (r_\varphi/\omega_i)\|(\eta-B\varphi)_i\|<\infty
\]
uniformly in the ambient number of variables. The same polynomial-in-\(\beta\) constants control the displayed bound.

Thus the actual conditional full Legendre source polynomial has an ambient-volume-independent weighted radius at every fixed width and fixed finite patch; along \(\beta=4\log N\) the proved radius is at worst inverse polylogarithmic, not a uniform positive lower bound at growing cutoff. This is distinct from termwise locality or a fixed-field log. It does not treat large or arbitrary rough pinned exteriors, growing block width, or the unconditioned physical source norm required by B08.5/C15. No rubric credit follows.

Independent audit confirmed the exponential cost per rank-two source, factorial cancellation, and the contraction. In particular the coefficient anchor is deliberately ω_i^4, not merely ω_i^2: two spare powers remain after weighting source coordinates, so the exterior label sum has no volume factor.
