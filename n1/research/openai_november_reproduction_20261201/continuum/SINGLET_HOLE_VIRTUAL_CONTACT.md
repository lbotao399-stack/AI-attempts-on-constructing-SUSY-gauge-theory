# A far-virtual singlet can survive a true bare-hole insertion

This is a finite gauge-invariant CAR transfer example. It uses a bare number operator for the scalar and a color-determinant odd pin, and implements the complete Haar singlet projection. It is not the lattice Wilson–Majorana transfer or the actual Ward numerator. It excludes an argument that uses singletness, parity, and bare-hole form alone to annihilate the leading far-virtual term.

Take two quasiparticle triplets \(\alpha_i,\beta_i\), \(i=1,2,3\), rotating together in the real adjoint representation of \(SU(2)\). The quasiparticle vacuum \(|0\rangle\) is gauge invariant. Define the two **bare** adjoint triplets by the canonical Bogoliubov map
\[
 a_i=u\alpha_i+v\beta_i^\dagger,\qquad
 b_i=u\beta_i-v\alpha_i^\dagger,\qquad u^2+v^2=1,
\]
with \(u,v>0\), e.g. \(3/5,4/5\). Define \(H_0=6-\sum_i(a_i^\dagger a_i+b_i^\dagger b_i)\) and the self-adjoint odd unitary \(A=i\prod_{i=1}^3(a_i+a_i^\dagger)\) in the indicated order. The latter is invariant because the three Hermitian rows rotate by a proper orthogonal matrix. Both preserve the physical Haar-invariant Fock space.

For \(N\ge 4\), use the positive transfer \(X=r^{n_\alpha}2^{-n_\beta}\), \(r=1-1/N\), restricted to the Haar-invariant space. Select the two-dimensional external subspace spanned by the invariant vacuum and \(|t\rangle=\alpha_1^\dagger\alpha_2^\dagger\alpha_3^\dagger|0\rangle\). Their transfer eigenvalues are \(1,r^3\), with physical log gap \(O(1/N)\) in one-step units. This space is a spectral subprojection of the low transfer window, since these endpoint eigenvalues are nondegenerate on their respective particle-number sectors. Use the unchanged thermal normalization \(Z=\operatorname{Tr}_{\rm singlet} X^N\). The positive family \(X(s)=X^{1/2}e^{sH_0}X^{1/2}\) has relative derivative \(H_0\), and the symmetric mark \(S(s)=X^{1/2}e^{sH_0/2}A e^{sH_0/2}X^{1/2}\) contains both literal contacts. Centering \(H_0\) subtracts a scalar immaterial to far-virtual entries.

The intermediate states \(|q_i\rangle=\alpha_i^\dagger\beta_i^\dagger|0\rangle\), with the quasiparticle ordering \(\alpha_1,\alpha_2,\alpha_3,\beta_1,\beta_2,\beta_3\), have common transfer eigenvalue \(z=r/2\). In particular the sum \(\sum_i|q_i\rangle\) is exactly a singlet. Direct CAR gives
\[
 H_0|0\rangle=6u^2|0\rangle-2uv\sum_i|q_i\rangle,\quad
 \langle t|A|q_i\rangle=-iu^2v .
\]
By Pauli saturation \(H_0|t\rangle=3|t\rangle\): its pair-creation terms have no empty \(\alpha\) row and its annihilation terms have no occupied \(\beta\) row. Thus \(H_0\) has no off-diagonal matrix entry reaching \(|t\rangle\).

Use the joined scalar transport from the far-virtual contact expansion: \(B_{pq}=\frac12\coth(\frac12\log(\lambda_p/\lambda_q))(H_0)_{pq}\) on the far virtual band. The \(|q_i\rangle\) band belongs to the high-internal plateau for any cutoff \(d=o(1)\) in one-step energies. The joint bulk-plus-symmetric-contact relative derivative is \([B,A]\). All terms contributing to this particular matrix element are in the displayed singlet intermediate line: the \(BA\) contribution is zero, while
\[
 \langle t|[B,A]|0\rangle
  = i\,6u^3v^2\frac{1+z}{2(1-z)}.
\]
The \(j=0\) leading far-virtual contact gives this same element, because the incoming low external transfer is exactly the upper edge \(\lambda_*=1\). Haar projection neither reweights nor cancels any of these terms. One may compute in the full color-coordinate basis since the intermediate vectors selected after either \(H_0\) or \(A\) are invariant whenever the adjacent external vector is invariant; the three individual coordinates above just expand the invariant line.

For example use the invariant self-adjoint odd reader \(J=i(|t\rangle\langle0|-|0\rangle\langle t|)\). For any original paired powers \(a+b=N\), the normalized contribution from those two external entries is positive and equal to
\[
 \frac{6u^3v^2(1+z)}{2(1-z)}
 \frac{r^{3a}+r^{3b}}{Z}.
\]
Uniformly in the split, \(1\le Z\le (1+r^N)^3(1+2^{-N})^3\le64\) and \(r^{3N}\ge (3/4)^{12}\), giving nonzero order-one scale. Reversing the reader sign reverses this paired value, so the algebra gives no universal positivity comparison for prescribed Ward readers either.

This example retains both arcs, the two symmetric mark contacts, the genuine centered bare-hole derivative, and exact singlet external and virtual states. It does not identify its chosen mark or reader with the original Wilson supercurrent or prove that the complete original electric-plus-magnetic signed contact fails to cancel. Those interacting matrix elements at the actual Wronskian scale remain open.
