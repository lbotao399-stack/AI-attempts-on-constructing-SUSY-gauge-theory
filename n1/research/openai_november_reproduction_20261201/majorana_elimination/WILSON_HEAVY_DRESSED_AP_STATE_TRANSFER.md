# Exact dressed AP state transfer on one heavy Wilson history

Write the original heavy Wilson matrix as \(D\) at \(m=-1/2\), with every spatial color and spin coordinate present. In temporal gauge the temporal link is one away from the original AP seam; any original fundamental holonomy is retained as an adjoint sitewise matrix \(\mathcal H\) at the seam, with the convention \(\psi_N=-\mathcal H\psi_0\). At each physical slice let \(A_t=\tfrac12 I+W_{\mathrm{sp},t}\succeq\tfrac12 I\) and let \(V_t=(\sum_i\gamma_i S_{i,t})_{+-}\). The spatial Dirac term is anti-Hermitian and flips \(\gamma_0\), so its reverse block is \(-V_t^\dagger\). In spin order \((-,+)\) the exact driven equations are
\[
 A_t\psi^-_t-V_t^\dagger\psi^+_t-\psi^-_{t+1}=f^-_t,\qquad
 A_t\psi^+_t+V_t\psi^-_t-\psi^+_{t-1}=f^+_t.
\]
Let \(\Phi_t=(\psi^-_t,\psi^+_{t-1})\). Solving the second equation first, then substituting into the first, gives
\[
 \Phi_{t+1}=\mathcal T_t\Phi_t+B_tf_t,\qquad
 \psi_t=C_t\Phi_t+L_tf_t,
\]
where
\[
 \mathcal T_t=\begin{pmatrix}
 A_t+V_t^\dagger A_t^{-1}V_t&-V_t^\dagger A_t^{-1}\\
 -A_t^{-1}V_t&A_t^{-1}
 \end{pmatrix}
 =
 \begin{pmatrix}I&-V_t^\dagger\\0&I\end{pmatrix}
 \begin{pmatrix}A_t&0\\0&A_t^{-1}\end{pmatrix}
 \begin{pmatrix}I&0\\-V_t&I\end{pmatrix},
 \qquad
 C_t=\begin{pmatrix}I&0\\-A_t^{-1}V_t&A_t^{-1}\end{pmatrix},\quad
 B_t=C_t^\dagger\gamma_0,\quad L_t=\begin{pmatrix}0&0\\0&A_t^{-1}\end{pmatrix}.
\]
Thus all slice factors are positive Hermitian and uniformly bounded with bounded inverse. They use only the corresponding original slice, with no altered reference vacuum or independent color averaging. Their product is ordered and need not be Hermitian. In particular, positivity of separate \(\mathcal T_t\) does not authorize dropping the Pfaffian sign.

Let \(\Pi_{b:a}=\mathcal T_{b-1}\cdots\mathcal T_a\) for \(b>a\) and use the identity for \(b=a\). Extend the holonomy to both state spin blocks. The exact antiperiodic solution is
\[
 \Phi_0=-(\Pi_{N:0}+\mathcal H)^{-1}\sum_{r=0}^{N-1}\Pi_{N:r+1}B_rf_r,
 \quad
 \Phi_s=\Pi_{s:0}\Phi_0+\sum_{r<s}\Pi_{s:r+1}B_rf_r .
\]
Together with \(C_s,L_s\) this produces the entire original Wilson inverse and its coincident contact. Singular fields can retain the original undivided Pfaffian cofactors by polynomial continuation from regular fields; no division by a possibly vanishing Pfaffian is needed in a marked integral. An exact modular replay of the transfer recovery and original source equations (both AP seam signs) passed 4,090 nondegenerate driven systems with scalar spin blocks and nontrivial seam twists. This replay tests the recurrence identities; the matrix derivation does not require commuting spatial blocks.

## Exact orientation on reflected histories

Set \(\mathcal H=I\), which is an explicit restriction on the original temporal holonomy. If the spatial slice sequence in temporal gauge is palindromic, \(\mathcal T_{N-1-j}=\mathcal T_j\), then its monodromy is \(L^\dagger L\) for even \(N\), or \(L^\dagger \mathcal T_{\mathrm{mid}}L\) for odd \(N\). It is positive definite, so \(\Pi_{N:0}+I\) is invertible. Exact recurrence therefore excludes a Wilson zero at every such field. Interpolating the independent first-half spatial links and the central slice, if any, through the connected fundamental link group while reflecting them in the second half gives a path to the uniform free field on this same class. The oriented original real Pfaffian cannot change sign along it, so its sign on this class is its free-anchor sign. No small-curvature bound is used. This includes any static spatial field at identity holonomy. For even \(N\), a state impulse at the initial cut propagated to the midpoint has response \(L(I+L^\dagger L)^{-1}\); its singular values are \(s_j/(1+s_j^2)\le1/2\) before bounded endpoint factors. This midpoint statement is not a bound relative to the required original current at \(N/3\).

Near a reflected history, writing the complementary half product as \(R=L^\dagger+E\), a branch-safe sufficient resolvent norm is
\[
 \|(I+L^\dagger L)^{-1/2}\,E L\,(I+L^\dagger L)^{-1/2}\|<1.
\]
It gives invertibility since \(I+RL\) equals the unperturbed positive matrix plus \(EL\). To extend the *oriented sign* this inequality must hold along a physical link path from the reflected reference, not merely at the endpoint. Such a path control and an original-measure estimate of this chart are not supplied here.

## Resummation of the static curvature secular term

For the homogeneous non-Abelian small field with \(R_{1,2}=e^{\epsilon L_{1,2}}\), [previous AP secular calculation](../ward_mass/WARD_HEAVY_NATIVE_AP_SECULAR_CURVATURE.md), restrict only for this test to the invariant zero-spatial-momentum block. The static transfer \(\mathcal T_\epsilon\) is Hermitian. Near \(\epsilon=0\) its two bands are separated near \(a=1/2\) and \(a^{-1}=2\). Its stable band is transported to the free spin-minus subspace by the canonical analytic isometry from the graph of its spectral projection. In that frame its effective matrix is
\[
 \mathcal T_{\rm st}(\epsilon)=aI+\epsilon^2 K+O(\epsilon^4),\qquad
 K=\frac16(L_1^2+L_2^2)+\frac23\gamma_1\gamma_2L_3 .
\]
To see the coefficient directly, the upper-left block is \(A_\epsilon+V_\epsilon^\dagger A_\epsilon^{-1}V_\epsilon\), with \(A_\epsilon=aI-\tfrac12\epsilon^2(L_1^2+L_2^2)+O(\epsilon^4)\) and \(V_1^\dagger V_1=-[(L_1^2+L_2^2)+\gamma_1\gamma_2L_3]\). The virtual upper-to-lower-to-upper term is \(\epsilon^2 a^{-2} V_1^\dagger V_1/(a-a^{-1})\), with \(V_1=\partial_\epsilon V|_0\). Combining the two coefficients gives \(-\tfrac12-\{a^{-1}+a^{-2}/(a-a^{-1})\}=\tfrac16\) and \(-\{a^{-1}+a^{-2}/(a-a^{-1})\}=\tfrac23\). The canonical isometry is equivariant under \(\epsilon\mapsto-\epsilon\), since \(\mathcal T_{-\epsilon}\) is conjugate by the temporal spin grading; on the reference spin-minus subspace that grading is scalar, so the effective block is even and the next error is \(O(\epsilon^4)\).

The propagator pole \(z\) is exactly the corresponding eigenvalue of \(\mathcal T_\epsilon\): a Fourier mode \(\psi_t=z^t u\) gives state \(\Phi_t=z^t(u^-,z^{-1}u^+)\), so \(D(z)u=0\) if and only if that state is a \(z\) eigenvector. Thus the transfer calculation and the prior Schur pole expansion refer to the same roots, including their sign and spin degeneracy.

When \(\mathcal H=I\) and the one-slice transfer is constant, for \(s>r\) the exact state bridge is
\[
 \mathcal T_\epsilon^{s-r-1}(I+\mathcal T_\epsilon^N)^{-1}.
\]
On its stable band, replace the propagation power by \((aI+\epsilon^2K)^n\), \(n=s-r-1\), and retain both endpoint frame changes. Discrete telescoping bounds the replacement in operator norm by \(C n\epsilon^4 (a+C\epsilon^2)^{n-1}\). The AP correction on the stable band is exponentially small, and the reciprocal temporal arc from the unstable band is retained by the exact denominator. In the regime \(n\epsilon^2\le C_0\), relative to the free scale \(a^n\), the dressed-power remainder is \(O(n\epsilon^4)\). At \(\epsilon\sim n^{-1/2}\), the stable power relative to \(a^n\) approaches \(\exp(n\epsilon^2K/a)\) with vanishing error. This analytically resums the static secular curvature rather than opening it against a bare transfer.

The factorization is valid on all physical histories with original sources, but the perturbative stable-band resummation and the exact Pfaffian sign statement have the explicit restrictions above. The \(E/B\) mark in the homogeneous test can vanish, and neither the signed chart complement nor the interacting Ward gate at \(N/3\) is proved.

[Independent exact replay](check_heavy_dressed_ap_state_transfer.mjs): 158 finite-field disordered systems with noncommuting spatial blocks and identity or twisted AP seams. Both the global direct solve and ordered-history solve return the same original source response.
