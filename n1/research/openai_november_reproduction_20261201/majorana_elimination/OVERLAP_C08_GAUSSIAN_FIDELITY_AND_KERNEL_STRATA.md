# Exact overlap Gaussian fidelity and a kernel-resolved C08 normalization bound

Research receipt following the separately reviewed adjoint-overlap C08 closure (commit 292c6fc89a707bb38a19bf7f69b0deb72c1dbdf9). Keep its original unmodified Haar law, gauge weight \(W\), admitted support, thermal signs, and normalized coefficient-vector measures \(\nu_m=W\Psi_m\,d{\cal H}/Z_m\). This is a refinement of the finite same-cutoff estimate, not an additional scoring event or a comparison between spacings.

## Complete source vector in a common unitary charge basis

There are \(L=6|\Lambda|\) skew pairs. On each fixed gauge field the adjoint overlap \(D\) is normal, with eigenvalues on \(\operatorname{Re}z=|z|^2\), and charge transpose gives \(DJ=JD^\dagger\) with \(J=C^{-1}\) times complex conjugation and \(J^2=-1\). In particular \(J\) preserves each eigenspace: its antilinearity conjugates the \(D^\dagger\) eigenvalue. An orthonormal \(J\)-pair basis in each eigenspace makes \(C\) block-unit-skew and \(CD_m\) block-\(z_j(m)\)-skew after a single unitary congruence, where \(z_j(m)=z_j+m(1-z_j)\). The basis is independent of \(m\) at fixed gauge field. Gaussian coefficients become a tensor product of \(v_j(m)=(1,z_j(m))\) with orthonormal pair-slot basis. Unitary coordinate changes on the Grassmann algebra and the original fixed signed-complement source permutation are isometries in the complete coefficient norm. No coefficient or kernel stratum is discarded.

Let \(r_j=|z_j|^2\), \(s_j=|1-z_j|^2=1-r_j\), \(t_j=s_j/(1+r_j)\) and \(a_j=\overline z_j(1-z_j)/(1+r_j)\). The \(a_j\) are purely imaginary and sum to zero by the charge-pair multiplicities of conjugate eigenvalues; on a real mode \(a_j=0\). Both following product identities are exact:
\[
 Q(m)=\frac{\|\Psi_m\|^2}{\|\Psi_0\|^2}=\prod_j(1+m^2t_j),\qquad
 B(m)=\frac{\langle\Psi_0,\Psi_m\rangle}{\|\Psi_0\|^2}
      =\prod_{\operatorname{Im}z_j>0}(1+m^2|a_j|^2).
\]
The second product uses each positive-imaginary charge block with multiplicity and its conjugate partner. Both real modes remain in \(Q\), and the factors for them in \(B\) are one. In particular \(B\) is real and \(\ge1\). Hence the exact source difference and a uniform bound are
\[
 \frac{\|\Psi_m-\Psi_0\|^2}{\|\Psi_0\|^2}=Q(m)+1-2B(m)
 \;\le\;Q(m)-1\;\le\;\exp(m^2\textstyle\sum_j t_j)-1 .
\]
There is no linear volume factor in the small-mass norm after taking the square root: \(\sqrt{Q(m)-1}\le m\sqrt L\,e^{Lm^2/2}\) for \(0\le m\le1\). Equality in the first inequality holds when all blocks are real, including the all-zero test, so that improvement cannot be obtained by deleting kernel modes.

One may independently differentiate the tensor orthogonally to check the local rate. The squared relative derivative is
\[
 \frac{\|\partial_m\Psi_m\|^2}{\|\Psi_m\|^2}
 =\sum_j\frac{s_j}{(1+|z_j(m)|^2)^2}
   +m^2\left(\sum_j\frac{s_j}{1+|z_j(m)|^2}\right)^2
 \le L+m^2 L^2 .
\]
The first term comes from pairwise orthogonal perpendicular factors at distinct pairs, the second from the common parallel component, whose imaginary contributions cancel. Integrating and using \(\|\Psi_m\|\le2^{L/2}\) gives \(2^{L/2}(m\sqrt L+m^2L/2)\), independently of the preceding exact-fidelity bound.

## The only possible linear term in the actual vacuum normalization

The original positive vacuum polynomial at fixed field has the form
\[
 p_m=m^{k_0}\prod_{\operatorname{Im}z_j>0}(r_j+s_jm^2),
 \qquad k_0=\tfrac12\dim\ker D .
\]
Thus its linear coefficient is \(b_1(U)=\mathbf1_{k_0=1}\prod_{\operatorname{Im}z_j>0}r_j\), while each higher coefficient is nonnegative. Put \(Z'_0=\int W b_1\,d{\cal H}\). For \(0\le m\le1\) the exact gauge integral obeys the stratified bound
\[
 0\le Z_m-Z_0 \le m Z'_0 +m^2(Z_1-Z_0-Z'_0).
\]
In particular the normalization difference is quadratic if the original gauge measure of the single-charge-pair kernel stratum vanishes. This is an if-statement, not a proof of index divisibility by four or gauge-domain typicality. Keeping \(Z'_0\) explicit usually gives a sharper bound than just \(m(Z_1-Z_0)\), without assuming such a selection rule.

Finally keep both actual unsquared normalizers. Set \(\mathcal R_0=Z_0^{-1}\int W\|\Psi_0\|d{\cal H}\) and \(S_m=\sqrt{(1+m^2)^L-1}\). The full coefficient measure with total variation norm given by integration of its coefficient norm obeys
\[
 \|\nu_m-\nu_0\|_{\rm TV}
 \le \mathcal R_0\,\frac{Z_0 S_m+(Z_m-Z_0)}{Z_m}.
\]
This is a direct subtraction on the original Haar domain, not pointwise division by a vacuum Pfaffian. A sharper integrand uses \(\sqrt{Q+1-2B}\) before gauge integration. All test functionals already accepted for C08 can be applied to this full-vector bound. The gauge-integrated denominator expense and the physical critical trajectory are still separate. This receipt changes no gate or score.

The independent exact rational checker compares enumerated source tensors and differentiated tensors with the product expressions, verifies the stratified vacuum floor on zero-, one- and multiple-kernel-pair fixtures, and passes 1,464 exact assertions over 108 fixtures.
