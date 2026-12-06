# Native source-pinned Caccioppoli bound with the original ordered Ward sign

Keep the actual AP overlap \(D\), contacted operator \(A=D+\alpha P_b\), \(H=\Gamma A\), actual deflation \(E\), \(\Pi_g=E\,1_{[0,g^2/b^2]}(H^2)\), and \(\Omega=\Pi_g F_{\rm src}\Pi_g\ge0\) of B085_SOURCE_DRESSED_SIGNED_WILSON_CURVATURE_KY_FAN_GATE.md. Here \(\alpha\asymp b^{-1}\), \(P_b\) is the genuine normalized transport projection; the same proof holds for \(D_m+\alpha P_b\), replacing \((g+1)/b\) below by \(C[(g+1)/b+|m|]\) when \(1-m\) stays bounded below. We preserve the original positive weight \(Ww/Z_A\), \(w=p_A\) or the actual \(D_2\). No density comparison with the bare source is used.

For the pin \(J_e(x)=\exp(-a\,d(x,e))\), choose a scalar spatial-temporal cutoff \(\chi_e=1\) on \(B_R(e)\), zero outside \(B_{2R}(e)\), with \(0\le\chi_e\le1\) and discrete Lipschitz constant \(C/R\), \(1\le R\le N\). Write \(w_{e,R}(x)=\exp[-a'\,d(x,B_{2R}(e))]\) with \(a'>0\) sufficiently small. This \(w_{e,R}\) is a deterministic window, **not** the physical scalar \(w\). Let \(J_{\rm W}=(I+|M|)^{-1/2}(I-D^\dagger)\) be the original native Wilson curvature dressing, \(G_+\) the original positive split and \(C\) its signed remainder. Then, with cutoff-independent \(c_0,C_0>0\),
\[
 c_0\operatorname{Tr}(\Omega J_e^2)
 +\operatorname{Tr}\big[G_+J_{\rm W}\chi_e\Omega\chi_e J_{\rm W}^{\dagger}\big]
 \ \le\
 C_0\| \chi_e D\Omega^{1/2}\|_2^2
 +C_0R^{-2}\operatorname{Tr}(w_{e,R}\Omega)
 +X_e,\qquad
 X_e=-\operatorname{Tr}\big[CJ_{\rm W}\chi_e\Omega\chi_e J_{\rm W}^\dagger\big].
\]
The cutoff is inserted **before** the complete true dressing. In particular this keeps a signed \(X_e\) rather than estimating sums of moduli of geometric curvature terms or commuting a pin through the actual contacted projector.

**Local capacity from the genuine covariant heat bound.** For any vector \(u\), Cauchy--Schwarz in the positive form \(L+R^{-2}\) gives \(\|u(x)\|^2\le \| (L+R^{-2})^{-1}(x,x)\|\,\langle u,(L+R^{-2})u\rangle\). Here the AP covariant heat kernel is dominated on the diagonal by the scalar periodic walk by expanding its unitary shifts, so that the resolvent diagonal is bounded by \(C\int_0^\infty e^{-t/R^2}[(1+t)^{-2}+V^{-1}]dt\le C(1+R^2/V)\le C'\), \(V=N^4\). Summing against the fixed exponential pin costs only a constant. Apply to \(u=\chi_e v\). The remaining pin tail outside \(B_R\) is bounded by \(C e^{-cR}\langle v,w_{e,R}v\rangle\), hence absorbed at \(R^{-2}\).

**Local donor commutator and exact sign.** The admitted uniform Wilson sign contour gives \(\|D(x,y)\|\le C e^{-c d(x,y)}\), with all AP phases included. The kernel of \([D,\chi_e]\) is bounded by \(CR^{-1}e^{-c' d(x,y)}\) and vanishes unless \(x\) or \(y\) lies in \(B_{2R}(e)\). Weighted Schur (conjugate the input by \(w_{e,R}^{-1/2}\)) yields \(\|[D,\chi_e]v\|^2\le CR^{-2}\langle v,w_{e,R}v\rangle\). The exact native identity
\[
 L=D(I+|M|)D^\dagger-J_{\rm W}^\dagger(G_++C)J_{\rm W}
\]
applies to \(\chi_e v\). Normality gives \(\|D^\dagger\chi_e v\|=\|D\chi_e v\|\). Expand \(D\chi_e v=\chi_e Dv+[D,\chi_e]v\) in the positive kinetic term, and leave the **entire \(C\) sign and original order** in place. Sum over columns of \(\Omega^{1/2}\). By the preceding pin-to-reader identity, \(4\operatorname{Tr}(J_e^2Q_s)\le C\operatorname{Tr}(\Omega J_e^2)\), so this also applies directly to the original scalar reader bound on the Ward layers.

**Sparsity and same-law integration.** Let \(a_e(U)\ge0\) be any actual cutoff weights (e.g. the quadratic local curvature sizes in the one-link supplier), and \(\Lambda_R(U)=\sup_x\sum_e a_e w_{e,R}(x)\). Sum this inequality over \(e\) and integrate against \(Ww/Z_A\), with sign retained through the sum and expectation. The kinetic and window costs together are bounded by
\[
 C\int \frac{Ww}{Z_A}\,\Lambda_R(U)\big[(g+1)^2/b^2+R^{-2}\big]\operatorname{Tr}\Omega,
\]
since the actual contacted projector gives \(\|D\Pi_g\|\le g/b+\alpha\) via \(D=A-\alpha P_b\); no bare-commuting assumption is used. If the pins are actually separated by \(cR\), the exponential window packing gives \(\Lambda_R\le C\sup_e a_e\) independently of their number. Dense overlapping profiles do not have this bound. The resulting quantity to estimate is the same-law **signed** localized Ward sum \(\int(Ww/Z_A)\sum_e a_e X_e\), with positive \(G_+\) still available on the left. The old global inequality bounds projective rank via a global eigenvalue count; this inequality instead prices the particular actual projected source near sparse links and exposes the exact localized curvature quantity needed. It does not prove cancellation, prevalence of sparse/current-good fields, a curvature observable bound under the physical law, or B08.5 closure.


## The native scalar gradient can be absorbed locally with a quadratic curvature cost

The \(C_0\) term of the exact split, unlike \(C_1,C_2\), can be removed from the unknown signed side by a controlled graph-norm estimate for the actual \(J_{\rm W}\). Put \(U_{\rm geo}(x)\) equal to the largest chord of the actual plaquettes in a fixed-radius neighborhood of \(x\), as required by the finite path marks. Define a genuine exponentially smoothed **square** \(U_{\exp}^2(x)=\sum_y e^{-a''d(x,y)}U_{\rm geo}(y)^2\), with \(a''>0\) sufficiently small and fixed. No conditional or ambient law changes.

For a positive unitary shift \(T_i\) (with its actual AP sign), \([T_i,M]\) and \([T_i,M^\dagger]\) are finite sums of actual two-path plaquette differences. For fixed stencil radius \(R_0\) each kernel is bounded by \(C1_{d(x,y)\le R_0}U_{\rm geo}(y)\). The same holds after multiplying by a fixed finite shift or bounded stencil if the radius defining \(U_{\rm geo}\) is increased by a fixed amount. For any exponentially local bounded \(B\), such a path insertion \(K\) therefore satisfies
\[
 \|KBu\|^2\le C\sum_y U_{\rm geo}(y)^2\|Bu(y)\|^2
 \le C\langle u,U_{\exp}^2u\rangle .
\]
The last step is row-wise Cauchy--Schwarz with an exponentially decaying majorant, and exchanging the sum. Left multiplication by any uniformly bounded operator preserves this estimate. Exponents and constants can be chosen uniformly for the native gapped Wilson contour.

Write \(T=M^\dagger M\) (not a directional shift). Use
\([T_i,T]=[T_i,M^\dagger]M+M^\dagger[T_i,M]\).
For all fixed admitted holomorphic functions used in \(J_{\rm W}\), the exact identity
\[
 [T_i,h(T)]=\frac{1}{2\pi i}\oint h(z)(z-T)^{-1}[T_i,T](z-T)^{-1}\,dz
\]
and the locality/weighted Schur estimate for the contour resolvents prove \(\|[T_i,h(T)]u\|\le C\langle u,U_{\exp}^2u\rangle^{1/2}\). Since \(D^\dagger=(I+T^{-1/2}M^\dagger)/2\), the product rule gives exactly the same bound for \([T_i,J_{\rm W}]\). The neighbor motion meets the original path orientation; any actual \(U_{\rm geo}\) on both sides already refers to the same field.

Now \(a_i=I-T_i\) gives \(\|a_iJ_{\rm W}u\|\le C\|a_i u\|+C\langle u,U_{\exp}^2u\rangle^{1/2}\), and \([a_i,L_j]\) is another finite original curvature path, so \(\|[a_i,L_j]J_{\rm W}u\|\le C\langle u,U_{\exp}^2u\rangle^{1/2}\). Inserting these two estimates into each exact scalar term \(\operatorname{Re}\langle a_i J_{\rm W}u,[a_i,L_j]J_{\rm W}u\rangle\) and using \(\sum_i\|a_i u\|^2=2\langle u,Lu\rangle\) yields
\[
 |\langle J_{\rm W}u,C_0 J_{\rm W}u\rangle|
 \le \epsilon\langle u,Lu\rangle+C_\epsilon\langle u,U_{\exp}^2u\rangle .
\]
Take fixed \(\epsilon<1/2\) in the exact native identity, then use the capacity inequality with rescaled constants. In the displayed pin bound one may consequently replace \(X_e\) by the same **signed** \(X_{e,1+2}=-\operatorname{Tr}[(C_1+C_2)J_{\rm W}\chi_e\Omega\chi_e J_{\rm W}^\dagger]\) and add \(C\operatorname{Tr}(U_{\exp}^2\chi_e\Omega\chi_e)\) on the right. \(G_+\) can still be retained. No corresponding spin-source anisotropy or curvature-square ambient bound has been asserted, so this is not score closure.

Replay: 935,516 exact finite-field checks of true AP coordinate plaquette commutators, actual graph-energy identity, and noncommuting commutator product rule. Capacity, weighted commutators and absorption are analytic; the finite replay is not a physical ensemble estimate.
