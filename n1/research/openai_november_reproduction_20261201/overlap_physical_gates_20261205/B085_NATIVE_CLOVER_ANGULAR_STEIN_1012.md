# Same-history angular Stein reduction of the native signed C2 clover

Retain the sign of the Ward obstruction in B085_NATIVE_SIGNED_C2_CHIRAL_CLOVER_0912.md: its clover piece is plus the trace of the contracted source against \(\gamma_{ij}F_{ij}\), and each \(F_{ij}\) is the signed four-corner skew average. Rotate or transport rows, not the probability law. The reduction below applies term by term to any based plaquette \(P\) in this actual sum. For selected links first disintegrate the original Haar integration in the literal mutable link \(q\), keeping its exterior and all other marks fixed. A different term may use a different disintegration of the same original integral.

Choose the orientation \(P=q^\dagger s\) in the right-end frame, where \(s\) is its oriented staple; any basepoint move is a unitary color transport into the marked source, and inversion of the plaquette contributes the exact minus sign to its skew part. Signs from the original clover and this inversion remain the original signs. Let \(c\) be the unit six-staple center; if the staple sum vanishes choose any fixed center. At a fixed radius in link Haar write
\[
s=c(a+b),\quad q=c(x+r\xi),\qquad x\in[-1,1],\quad r=\sqrt{1-x^2},\quad |\xi|=1 .
\]
Here \(b,\xi\) are imaginary quaternions in one fixed oriented real frame. The literal Wilson factor of the six plaquettes is independent of \(\xi\) and the Haar measure is a constant times \(r\,dx\,d\sigma(\xi)\) with \(d\sigma\) uniform probability on the unit two-sphere. Put \(L_b z=b\times z\). For a unit quaternion \(a'+b'\), the skew part of its adjoint is \(2a'L_{b'}\) by direct multiplication of \((a'+b')z(a'-b')\) and its inverse orientation. The scalar and vector of \(q^\dagger s\) are \(xa+r\xi\cdot b\) and \(xb-ra\xi-r\xi\times b\). Consequently the exact three spherical harmonics \(H_k\in\mathbb R^3\) of the skew vector \(2a'b'\) are
\[
\begin{aligned}
H_0&=2(x^2-r^2/3)ab,\\
H_1(\xi)&=2xr[-a^2\xi-a\,\xi\times b+(\xi\cdot b)b],\\
H_2(\xi)&=-2r^2[a((\xi\cdot b)\xi-b/3)+(\xi\cdot b)(\xi\times b)].
\end{aligned}
\]
The last cross term has no constant part, since \(\mathbb E(\xi\cdot b)\xi=b/3\) and \(b\times b=0\); both quadratic expressions after this trace removal are harmonic homogeneous polynomials restricted to the sphere. No derivatives of the interface clipping nor of the Wilson radial law enter this decomposition.

Let \(p(\xi)\) denote the three original bivector/color coefficients times all remaining **literal** weights, including the true collar, original Pfaffian or saturated source weight, original window factors, and any \(q\)-dependent basepoint transport. Divide by nothing. Where the chosen exterior/ \(x\) has a zero partition the original angular integrand can simply vanish, and off the admitted collar one uses the zero extension of the weighted mark, not values of the donor there. For each angular shell where the weighted mark is weakly \(W^{1,1}\) on the sphere (or with the formula interpreted in distributions), the exact identity is
\[
 \int (H_0+H_1+H_2)\cdot p\,d\sigma
 =H_0\cdot\int p\,d\sigma
     +\tfrac12\int \nabla H_1:\nabla p\,d\sigma
     +\tfrac16\int \nabla H_2:\nabla p\,d\sigma .
\]
This is the spherical Green identity using \(\Delta H_k=-k(k+1)H_k\). If weak derivatives have not been established, the derivative pairings with smooth \(\nabla H_k\) are only distribution identities; alternatively \(\int H_1\cdot p=\int H_1\cdot[p(\xi)-p(-\xi)]/2\) and \(\int H_2\cdot p=\int H_2\cdot[p(\xi)-\langle p\rangle]\) require only integrability. Thus e.g. absolute raw nodes admit the finite-difference identity without a Fisher derivative, and no boundary/contact contribution can be discarded by this step. The original exterior and radius measures and original normalization are restored after taking the displayed angular integrals.

For a genuinely thermal native link with \(r,|b|\le K\beta^{-1/2}\), the sharp sizes are \(|H_0|=O_K(\beta^{-1/2})\), \(\|\nabla H_1\|_\infty=O_K(\beta^{-1/2})\), and \(\|\nabla H_2\|_\infty=O_K(\beta^{-3/2})\). Therefore the anisotropic quadrupole is suppressed two more cap powers; the dipole is reduced to the original angular variation of the weighted marked source. The generally nonzero angular mean remains a separate projected-exterior obligation at scale \(\beta^{-1/2}\), before any native signed cancellation. The identity does not assume fixed rows or replace the reader by a bare approximation. To use the calculation in the original integrated Ward bound, control both the literal \(H_0\) pairing and marked angular derivative/finite-difference cost, plus the nonthermal exteriors in the original measure. Although an **unweighted common-frame sum** of all six \(H_{0,i}\) has cancellation \(\sum_i a_i b_i=O(\max_i|b_i|^3)\) near identity because \(\sum_i b_i=0\), the signed four-corner bivectors are not such a staple sum. Even for six centered staples, opposite small vectors with equal scalar and opposite assigned signs produce an \(O(|b|)\) weighted sum; no generic centering step removes this term. No gate or score is implied.

Replay verification: exact integer harmonic-coefficient tests and sphere-moment Green identities; these do not evaluate any physical mean.
