# Local Weyl scale needs off-block transfer, not only the covariant form order

This is a scope limit and an explicit sufficient condition for the higher positive mass stencil. Use the actual \(A=D^\dagger D\), the original AP covariant Laplacian \(L\) (a constant rescaling does not matter), original local diagonal anchor \(W_-\ge0\), and the unchanged raw conditional shell measure \(d\omega=p_W\,d\mu_g/Z_0\). Let \(P_0=\int_{\mathcal E}d\omega\), \(M_W=\int_{\mathcal E}\operatorname{Tr}W_-\,d\omega\), and let \(\int\) below mean the selected original shell. For a fixed trace \(M_W=P_0\operatorname{Tr}W_-\). The argument neither changes the bare mass nor estimates an ambient probability by a comparison Pfaffian.

## Rank-one positive counterexample to a local heat inference

For \(0<u\le1/4\), take on a two-site algebraic model
\[
 L=\tfrac14\begin{pmatrix}0&0\\0&1\end{pmatrix},\quad
 B_u=L+\tfrac14\begin{pmatrix}\sqrt u\\1\end{pmatrix}
                          \begin{pmatrix}\sqrt u&1\end{pmatrix}
       =\tfrac14\begin{pmatrix}u&\sqrt u\\ \sqrt u&2\end{pmatrix}.
\]
On the original chosen point \(e_2\), the \(L\)-heat diagonal is \(e^{-t/4}\le C(1+t)^{-2}\); \(0\le L\le B_u\le I\) and the added potential is positive rank one. The lower eigenvalue is between fixed positive multiples of \(u\); indeed \(4B_u\) has determinant \(u\), its largest eigenvalue is between \(2\) and \(2+u\). For the normalized lower eigenvector \((x,y)\), \(y/x=-\sqrt u/(2-4\lambda_-)\), so the \(e_2\)-localized weight is \(\asymp u\). In particular its genuine positive third-order band at scale \(u\) is \(\asymp u\), not \(O(u^2)\), even though the comparator has a Weyl-type local heat diagonal. Since the model has no finite-volume heat diagonal term at that anchor, adding such a term is not the reason for the loss. This also rules out obtaining the desired second resolvent power merely by squaring the form inverse inequality.

This failure need not come from violating the overlap circle algebra. Double \(B_u\) by the two chiral spaces and a two-dimensional spin pair on each site. Set \(A_0=B_u\otimes I_2\), \(M=\sqrt{B_u(1-B_u)}\otimes\mathrm{diag}(1,-1)\), and
\(D_{\rm alg}=\begin{psmallmatrix}A_0&M\\-M&A_0\end{psmallmatrix}\).
Then \(D_{\rm alg}^\dagger D_{\rm alg}=\operatorname{Re}D_{\rm alg}=A_0\oplus A_0\), it is \(\Gamma\)-Hermitian, and it is skew-charge compatible with \(C=\operatorname{diag}(I_2\otimes J,I_2\otimes J)\), \(J=\begin{psmallmatrix}0&1\\-1&0\end{psmallmatrix}\). The anticommutation of \(J\) with \(\mathrm{diag}(1,-1)\) gives the mixed charge sign. This is only an algebraic counterexample to deductions from form order, charge and the GW circle; it is not a native Wilson-sign gauge configuration. In the physical comparison the screened perturbation is even more structured, so actual off-block information could repair the estimate.

## Local Weyl supplier on a true physical shell

Let \(E=1_{\{0< A\le u\}}\) and for some \(\Lambda_0>1\) use \(P_{\rm lo}=1_{\{L\le\Lambda_0 u\}}\) and orthogonal shells \(P_j=1_{\{2^j\Lambda_0 u<L\le2^{j+1}\Lambda_0 u\}}\), \(j\ge0\). Write \(\lambda_j=2^j\Lambda_0 u\). The actual covariant heat domination including all AP phases gives
\[
 \|P_{\rm lo}W_-^{1/2}\|_{\rm HS}^2
       \le C[(\Lambda_0 u)^2+V^{-1}]\operatorname{Tr}W_-,
 \qquad
 \|P_jW_-^{1/2}\|_{\rm HS}^2
       \le C[\lambda_j^2+V^{-1}]\operatorname{Tr}W_-.
\]
For instance bound each spectral indicator by \(e\exp[-L/\lambda]\) at its upper endpoint. These statements use site diagonality and remain pointwise under the original gauge history.

A true **off-block** estimate sufficient to lift this to the physical same-anchor Weyl scale is
\(\|E P_j\|\le C(u/\lambda_j)^\eta\) with \(\eta>1\) and uniform constants on the original class. More generally, it suffices that \(E P_j W_-^{1/2}\) obey the resulting \(L^2(d\omega;\mathrm{HS})\) bound with corresponding constants and the original shell mass. Indeed, triangle in that Hilbert space and the heat estimates above yield
\[
 \|E W_-^{1/2}\|_{L^2(d\omega;\mathrm{HS})}
 \le C M_W^{1/2}\,[u+V^{-1/2}].
\]
Here \(\sum_{j\ge0}(u/\lambda_j)^\eta\lambda_j=O(u)\) only for \(\eta>1\). For disjoint output bands there is spectral orthogonality; no such orthogonality of the high **input** pieces after \(E\) is assumed. A generic form estimate gives only \(\|E P_j\|\lesssim(u/\lambda_j)^{1/2}\) when its curvature term can even be absorbed; it cannot pay this sum. At the physical \(u\asymp b^{-2}\), \(V\asymp b^4\), the volume term has the Weyl scale. A deeper terminal remainder or removal of the volume floor is a distinct condition.

One native way to target the off-block assumption is the exact Sylvester identity for \(X=EP_j\):
\[
 A_{\rm soft}X-X L_j = E(A-L)P_j,\qquad
 X=-\int_0^\infty e^{t A_{\rm soft}}E(A-L)P_j e^{-t L_j}\,dt .
\]
The inverse gap is \((\lambda_j-u)^{-1}\), so a projected mismatch budget \(C u^\eta\lambda_j^{1-\eta}\) would suffice. This statement keeps the actual spatial/color transitions of \(A-L\); replacing that operator by a scalar mean plaquette power is not justified. The same integral can work directly with the actual weighted anchor if the \(P_j e^{-tL_j}W_-^{1/2}\) columns are retained in the hypothesis.

Together with the positive geometric mass filter, such a native supplier gives the actual cubic-filter \(O(u^2+V^{-1})\) read at physical \(u\), provided the same supplier holds on the higher scales entering the unchanged original-law tail. It supplies no estimate below the volume floor. The rank-one counterexample identifies what the existing curvature screen lacks. No such off-block hypothesis is proved on the full original law in this note, and no scored gate closes.