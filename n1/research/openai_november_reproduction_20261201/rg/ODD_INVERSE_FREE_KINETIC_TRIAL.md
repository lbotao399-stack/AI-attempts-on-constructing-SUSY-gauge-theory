# Inverse-free kinetic endpoint test for dressed odd triples

Let \(H=K^{1/2}\), \(T=HAH\), \(A=vF\), and \(A^{1/2}H=UT^{1/2}\) as in [the polar commutator note](ODD_FOCK_RELATIVE_COMMUTATOR.md). For an odd Hermitian gauge-invariant multiplication trial \(X\), put \(Y=A^{-1/2}[A,X]A^{-1/2}\), \(B=A^{1/2}[H,X]\), \(M=U^* B\). Assume the appropriate forms close and the trace norms below are finite; no inverse of \(T\) is needed. The product rule gives
\[
 [T,X]=T^{1/2}U^*YU T^{1/2}+T^{1/2}M-M^*T^{1/2}.
\]
Insert this in the exact one-clock two-arc defect. The spatial-Fock term is bounded as before. The summed norms of the two kinetic terms agree by \(r\leftrightarrow N-2-r\) and adjoint. The sum for one kinetic term has exponents \(r+1,N-2-r\) in the squared trace eigenbasis, with total \(N-1\); scalar weighted AM--GM bounds it by
\[
 \frac N2\operatorname{Tr}T^{N-1}MM^*
 +\frac{N-2}{2}\operatorname{Tr}T^{N-1}M^*M .
\]
Therefore
\[
 D(X,X)\le \frac{3(N-1)}2\|Y\|^2_{U\rho U^*}
 +\frac{3}{2Z}\left[N\operatorname{Tr}T^{N-1}MM^*
 +(N-2)\operatorname{Tr}T^{N-1}M^*M\right].
\]
These are physical endpoint trace tests, not inverse-operator tests; the \(Z\)-normalized kinetic endpoint sums must be of order \(N^{-2}\) relative to the trial norm to establish the desired \(D/C_X(0)=O(N^{-1})\).

A concrete unit-norm trial uses one spin component and three individually covariant real Majorana row vectors \(w^a_{xb}=f_x\operatorname{Ad}(U(p_x))_{ab}\) from root-to-site paths \(p_x\), with \(\sum_x f_x^2=1\). The three rows are pointwise orthonormal. \(i\gamma(w^1)\gamma(w^2)\gamma(w^3)\) is a Hermitian odd involution, gauge invariant because the root action has determinant one, so \(C_X(0)=1\) on the Gauss space. A tree edge carrying downstream probability \(q_e=\sum_{x:e\in p_x}f_x^2\) has a precise derivative budget: for a real color generator \(J\) the row derivatives' projected Gram onto the orthogonal complement of the row plane is \(q_e(1-q_e)JJ^\mathsf T\). The in-plane variation has zero trace and drops from the volume element. Thus the normalized **full-Fock** Hilbert--Schmidt squared derivative is \(q_e(1-q_e)\|J\|_F^2\). Summing edges gives \(\tfrac12\mathbb E_{x,y\sim f^2}\mathrm{dist}_{\rm tree}(x,y)\) times the color factor, which scales at least linearly with spatial diameter for a macroscopically spread probability. This exhibits the tree cost after shared trunks cancel. It is not a kinetic lower bound in the actual Gauss thermal trace.

At identity links a smooth non-tree dressing of the same flat trial obeys the infinitesimal local gauge constraint \(\operatorname{div}V=B^{\rm col}\) on its link derivative vectors, up to a common sign convention. For a fixed color generator the charge-variation Gram in the same full-Fock metric is \(\langle B^{\rm col}_x,B^{\rm col}_y\rangle=\|J\|_F^2(\delta_{xy}p_x-p_xp_y)\) with \(p=f^2\), by the same exterior derivative. The Hilbert-valued Hodge minimizer is the gradient of \(G B^{\rm col}\), \(G=(-\Delta_{\rm spatial})^\dagger\), giving the sharp linearized lower bound \(\|J\|_F^2[G(0)-p^\mathsf T Gp]\) on total derivative square. For uniform \(p\) on a periodic spatial torus that reduces to a positive order-one number. This identifies a non-tree way to reduce the bare derivative budget, but neither the physical endpoint traces nor the overlap of the trial with the native renormalized odd current is estimated here.
