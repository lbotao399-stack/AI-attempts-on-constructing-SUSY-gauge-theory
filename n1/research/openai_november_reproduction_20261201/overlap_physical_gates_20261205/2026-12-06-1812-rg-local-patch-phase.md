# B08.5: direct same-history k=2 phase stability of finite admitted patches

Use the native capped adjoint AP overlap at fixed \(N^4\), and a literal flat commuting reference \(U_0\) with every momentum shift a fixed distance \(\kappa>0\) from the zero lattice momentum (the identity adjoint history qualifies, since time is AP). Let \(U\) be an actual admitted history agreeing with \(U_0\) except on \(r\) specified links, with \(r\) bounded independently of \(N\). The link positions need not be close to one another. Write \(S=\sum_e\|\Delta\mathrm{Ad}U_e\|\) for changed links and \(E\) for their finite union of endpoint sites. The operators \(D,D_0\) are the actual half-normalized overlap matrices. Physical complex mass is \(D_z=zI+(1-z)D\), and likewise \(D_{0,z}\).

**Localized perturbation and true determinant.** On both admitted endpoint histories the Hermitian Wilson kernel has the fixed collar gap. With \(W_x=e^{-a d(x,E)}I\) for sufficiently small fixed \(a>0\), the weighted resolvents of either kernel at \(\mathrm i s\), conjugated by \(W\) in either direction, have norm at most \(C/\sqrt{g^2+s^2}\), by finite range and a weighted perturbation of size \(O(a)\). The kernel difference is supported on \(E\times E\); both weights are identity there. Integrating the resolvent difference in the sign representation thus gives
\[
D-D_0=W\mathcal V W,\qquad \|\mathcal V\|\le C S,\qquad \sum_x W_x^{\rm scalar}\le C r .
\]
The determinant ratio at a fixed history (not a new law) is
\[
\frac{\det D_z}{\det D_{0,z}}=\det(I+K_z),\qquad
K_z=(1-z)\mathcal V W D_{0,z}^{-1}W,
\]
by cyclicity of the determinant. All finite-dimensional weighted operators are only proof intermediates, not replacing the marked native histories.

**Uniform local derivative estimates.** For each nontrivial overlap eigenvalue \(\lambda\) the number \(\lambda/(1-\lambda)\) is purely imaginary. In the sector \(|\arg z|\le\pi/4\) it follows that \(|\lambda+z(1-\lambda)|\ge c|\lambda|\), and the \(\lambda=1\) endpoint obeys this trivially. The flat Fourier symbol is normal, so the norm of every site-site matrix block of \(\partial_z^j D_{0,z}^{-1}\), \(j=0,1,2\), is bounded by
\[
C_j V^{-1}\sum_p h(p)^{-(j+1)/2}\le C_{j,\kappa},\qquad h(p)=|\lambda(p)|^2 .
\]
The last bound follows from \(h(p)\gtrsim |p|^2\) near the unique physical zero, fixed nonresonance, and \(j+1\le3<4\). Summing the weighted blocks gives \(\|\partial_z^j K_z\|_1\le C_\kappa S r^2\) uniformly for \(|z|\le1\) in this sector.

Assume the *localized actual pointwise* margin \(\|(I+K_0)^{-1}\|\le M\). It is automatic for sufficiently small \(Sr^2\), by the preceding estimate, but is not asserted on arbitrary finite or ambient native histories. For \(|z|\le c_\kappa/(1+MSr^2)\), the inverse of \(I+K_z\) has norm at most \(2M\) by the same straight-ray Taylor estimate and Neumann series. Let \(F(z)\) be the continuously oriented log relative Pfaffian, i.e. half the log determinant anchored at the positive massless real ratio. The margin excludes singular \(D\). Both physical determinants are even in \(z\) because chiral symmetry pairs every nonreal eigenvalue with its conjugate and their product at mass \(z\) is \(h+(1-h)z^2\); any remaining unit eigenvalues contribute 1, and the margin/reference exclude zero eigenvalues. Thus \(F'(0)=0\) exactly, irrespective of the size of the linear derivative of an individual resolvent. Differentiating along the ray,
\[
F''(z)=\tfrac12 \operatorname{Tr}\left[(I+K_z)^{-1}K_z''
 -(I+K_z)^{-1}K_z'(I+K_z)^{-1}K_z'\right],
\quad
|F(z)-F(0)|\le C_\kappa(MSr^2+M^2S^2r^4)|z|^2 .
\]
The choice of half-log is exact since charge Pfaffians square to the corresponding determinants and orientation is fixed from positive real \(z=0\). It compares the original complex Pfaffians, not their separately rephased samples.

**Consequence.** At \(m=d/N,\ \mu=c/N\) with \(c>0\) and \(d\) fixed, the actual \(k=2\) \(z^2=(m^2+\mathrm i\mu^2)/(1+\mathrm i\mu^2)\) lies in that sector and \(|z|=O(N^{-1})\). With bounded \(r,S,M\), the literal unmodified phase differs from the explicit fixed flat phase by \(O(N^{-2})\); its real-part attenuation after only this deterministic phase rotation is \(O(N^{-4})\) pointwise. The two real-mass observables \(L,T\) also differ from their flat values by \(O(N^{-2})\), since each \(m_j=O(N^{-1})\) and both linear combinations of log Pfaffians sum to zero, cancelling \(F(0)\). This argument does not require \(T_{\rm flat}\to0\), and removes the artificial k=2 intermediate-shell logarithm from this conditional phase error.

For any unchanged real signed literal mark \(J\) integrated over such histories (same Haar/collar/coupling and the same properly normalized restrictions on both terms), compare \(\int JP_{\mu,2}\) with the real part of \((1+\mu^4)^{n/4}e^{-i\phi_{\rm flat}}\int J\,\mathrm{Pf}(CD_z)\). The absolute error is at most \(C N^{-4}Z_{|J|,\mu}\) on that restriction, with constant depending on \(\kappa,r,S,M,c,d\), and no division by a signed signal. No positivity of the mark except through its absolute envelope is assumed. This gives no probability that an interacting ambient configuration lies in such a finite-patch class. For example a topological patch may violate the massless margin. It must not be interpreted as a cutoff-uniform massless inverse on all histories or a closure of B08.5.
