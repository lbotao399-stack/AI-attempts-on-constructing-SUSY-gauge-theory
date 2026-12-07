# B02: full native Majorana RP on arbitrary static nonflat spatial gauge backgrounds

The spatial links may be genuinely nonflat, noncommuting, and completely spatially inhomogeneous, but are independent of Euclidean time. Take all temporal links identity, with the original AP fermion time signs on an even torus. This includes all such backgrounds in the complete canonical hard collar and does not need any additional small-field/sparse condition. At every fixed such history the native half-normalized massless adjoint overlap has a strictly positive Pfaffian and satisfies the entire Majorana graded reflection positivity inequality with respect to the ordinary time link reflection. In particular its exact native Pf-weighted gauge integral with any positive weight over these static spatial links also has positive reflected Grams in arbitrary half-source degrees. This is a static-background theorem, not the time-dependent full ambient B02 statement.

## Noncommuting spatial operators: exact time pencil

Work on the finite spatial site–spin–color space, without any spatial momentum transform. Write the temporal symbol of the literal Wilson Dirac operator at \(M=1-\epsilon\) as
\[
 X(p)=A-\cos p+i\gamma_4\sin p,\qquad A=B+S.
\]
Here \(B=(1-M)I\) plus the Hermitian positive covariant spatial Wilson Laplacian, spin scalar, and \(S\) is the anti-Hermitian spatial symmetric-difference Dirac term with \(\{S,\gamma_4\}=0\). Thus \(A^\dagger=\gamma_4 A\gamma_4\). The exact product on real p is
\[
 X(p)^\dagger X(p)=T-2B\cos p,\qquad T=A^\dagger A+I.
\]
There is no assumption that B and S commute. Indeed the cross term proportional to \(\sin p\) vanishes by \(A^\dagger\gamma_4=\gamma_4A\), and \(\cos^2 p+\sin^2 p=1\). For real p, \(J_p=\gamma_4(A-\cos p)\) is Hermitian and
\[
 X=\gamma_4(J_p+i\sin p),\qquad X^\dagger X=J_p^2+\sin^2p.
\]
On the even AP time grid \(\sin p\ne0\). In particular the original Wilson sign is defined for every fixed static history even at \(\epsilon=0\), where B is only semidefinite. The overlap \(D=\tfrac12[I+X(X^\dagger X)^{-1/2}]\) is also invertible: if \(D\psi=0\), then \(U\psi=-\gamma_4\psi\) for \(U=(J_p+i\sin p)(J_p^2+\sin^2 p)^{-1/2}\), which is impossible because \(\langle\psi,-\gamma_4\psi\rangle\) is real while \(\operatorname{Im}\langle\psi,U\psi\rangle=\sin p\,\langle\psi,(J_p^2+\sin^2p)^{-1/2}\psi\rangle\ne0\). The literal positive mass continuation fixes the same positive orientation down to m=0. These analytic facts are independent of the admissible spatial-link restriction.

## Resolvent pole representation and positivity without a scalar momentum branch

For now let \(\epsilon>0\), so \(B>0\). The exact finite operator identity
\[
 D(p)=\tfrac12 I+\frac1\pi\int_0^\infty X(p)(T+u^2-2B\cos p)^{-1}\,du
\]
follows from the positive inverse square root. For each \(u>0\) diagonalize the Hermitian pencil
\[
 (2B)^{-1/2}(T+u^2)(2B)^{-1/2}
       =\sum_j \cosh E_j\,P_j
\]
with orthogonal spectral projections (group repeated eigenvalues). Each \(E_j>0\) because \(T+u^2-2B=(A-I)^\dagger(A-I)+u^2>0\). Set \(R_j=(2B)^{-1/2}P_j(2B)^{-1/2}\). Then the resolvent is exactly \(\sum_j R_j/(\cosh E_j-\cos p)\). For real E>0 put
\[
 J(E)=\gamma_4(A-\cosh E),\qquad K(E)=T-2B\cosh E=J(E)^2-\sinh^2 E.
\]
In particular \(J\) is Hermitian and the range of \(R_j\) is the eigenspace \({\cal L}_j=\ker(K(E_j)+u^2)\). Crucially, \(J(E_j)\) commutes with the positive \(R_j\), despite spatial noncommutativity. From \([J(E),K(E)]=0\), differentiation followed by compression to \({\cal L}_j\) kills the \([J'(E_j),K(E_j)]\) term and shows that \(J(E_j)\) restricted to \({\cal L}_j\) commutes with the compression of \(K'(E_j)=-2B\sinh E_j\). The restriction of \(R_j\) to this kernel is the inverse of the compression of \(2B\): a basis \(E=(2B)^{-1/2}\) times an orthonormal eigenbasis of \(P_j\) is \(2B\)-orthonormal there, and \(R_j=EE^\dagger\). This proves the required commutation. On the kernel \(J(E_j)^2=\sinh^2 E_j-u^2\), so
\[
 M_\pm=\mp\gamma_4 X(\pm iE_j)R_j
       =(\sinh E_j\mp J(E_j))R_j
       \quad\text{are Hermitian positive semidefinite.}
\]
Thus the key spectral positivity survives arbitrary spatial operator noncommutation. The use of resolvent residues avoids any choice of a scalar square-root cut on a matrix spectrum.

The infinite-time Fourier coefficient of \((\cosh E-\cos p)^{-1}\) is \(e^{-E|h|}/\sinh E\). Multiplication on the left by \(X(p)\) shifts time by \(\pm1\); at any nonzero integer h the result is exactly \(X(i\,\mathrm{sgn}(h)E)R_j e^{-E|h|}/\sinh E\), including \(|h|=1\) where one shifted coefficient is zero displacement. AP periodization for \(0<|h|<N\) gives the forward term with \(X(i\,\mathrm{sgn}(h)E)R_j\) times \(e^{-E|h|}\) and the backward term with **minus** \(X(-i\,\mathrm{sgn}(h)E)R_j\) times \(e^{-E(N-|h|)}\), both divided by \((1+e^{-NE})\sinh E\). This exact signed image computation can equivalently be done directly on the finite AP grid. It keeps both residues, including the opposite orientation which would give the wrong sign on a periodic rather than AP time circle.

## Majorana reflected cone with the original charge normalization

Use the native reflection, antilinear and order-reversing, with \(\Theta\psi(t)=C\gamma_4\psi(1-t)\) on the actual Majorana generators. The adjoint links can be represented as real orthogonal throughout, so the literal form \(C D\) is skew. Also \(\gamma_4 X(p)^\dagger\gamma_4=X(-p)\), and the exact polar identity gives \(\gamma_4 D(p)^\dagger\gamma_4=D(-p)\). Consequently the same-half actions are reflected copies of one another at a static spatial history, just as in the free Majorana reflection proof (Kikukawa–Usui, [arXiv:1005.3751](https://arxiv.org/pdf/1005.3751), §§II–IV).

For explicit mixed signs, write the cross action as \(\sum_{s\in-,t\in+}\psi(s)^T C D(s-t)\psi(t)\), using skewness and the native action half factor. Put \(s=1-u'\), \(t\ge1\) in plus coordinates. Then \(\gamma_4 D(s-t)\) is the positive sum/integral of \(M_-\) times \(e^{-E(t+u'-1)}\) and \(M_+\) times \(e^{-E(N-t-u'+1)}\) with the positive common coefficients derived above. Each time factor separates in \(u'\) and \(t\), and each spatial matrix is positive semidefinite. The exact identity \((C\gamma_4)^T=C\gamma_4\) means that a Gram decomposition gives precisely \(\sum \Theta(F)F\) with \(F\) linear in actual positive-half Majorana fields, including the two temporal terms. This verifies the mixed-action cone directly in the positive-exponent convention. Thus the finite Grassmann reflection cone argument (closure of the cone under products, same-half action absorption, and the ordinary top Berezin orientation) yields nonnegative raw \(\int \Theta(F)F e^{\frac12\psi^T C D\psi}\) for every allowed half polynomial, with no restriction to a finite selected degree. The top orientation agrees with the native positive normalization at literal massive \(m=1\), where the field action is a site contact; the exact \(D_m=mI+(1-m)D\) only adds same-half contact and positive cross scale before its positive-oriented massless limit.

The positive u-integral is legitimate in this finite algebra: evaluate at the finite AP Fourier modes, where each resolvent integral converges absolutely, approximate by positive finite sums and use closure of the cone. Finally let \(\epsilon\downarrow0\); AP even N keeps the actual finite Wilson gap by the explicit real-p formula, so all action matrices and finite Grassmann coefficients converge to exact canonical \(M=1\), and the cone inequality and positive body survive. After any spatial-link weight on the genuine static domain, gauge-invariant half coefficients are evaluated at the same static spatial links on both halves. The static raw inequality therefore integrates against the actual positive Wilson–Haar/collar weight and retains the native Pfaffian instead of replacing it by a free factor. Nothing here proves reflection positivity for spatial links fluctuating independently in different time slices, arbitrary temporal holonomies, or the ambient B02 gate. No score claim.


**Gauge-covariant version of the static sector.** The same result for genuine gauge-invariant half probes holds when all temporal-spatial plaquettes are exactly identity and each temporal Wilson loop has central fundamental holonomy (trivial in the adjoint). Fix a time-tree gauge by successive temporal parallel transports. The original AP field sign is unchanged, while all temporal adjoint links become identity, including their closing seam because the adjoint holonomy is trivial. Temporal plaquette flatness then makes the transformed spatial links independent of time. Spatial plaquettes may remain arbitrary nonflat and spatially inhomogeneous. Gauge-invariant probes can be evaluated with the transformed links/fields, so the static proof applies. A noncentral temporal Wilson loop cannot be removed by this argument, consistently with the earlier flat-toron fixed-history sign obstruction.

An independent floating algebra regression checked four generalized modes and both AP signs in each of 42 noncommuting 4-by-4 synthetic pencil fixtures. Across 336 tests the worst commutator magnitude was 1.45e-12 and the largest negative eigenvalue magnitude was 1.5e-16. This checked only the matrix factor algebra, not any physical gauge probability or spectral bound.
