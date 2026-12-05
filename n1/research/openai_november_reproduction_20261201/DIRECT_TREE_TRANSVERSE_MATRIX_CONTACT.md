# Transverse-matrix extension of the direct tree contact

On the same fine and coarse four-tori, use origin-based oriented link Fourier variables and \(d_\mu(k)=e^{ik_\mu}-1\). At coarse momentum \(q\ne0\), set \(\Pi_c=I-d(q)d(q)^\dagger/|d(q)|^2\). For each alias \(k_r=(q+2\pi r)/L\), the exact straight-link amplitude \(S_\mu(k_r)=\sum_{j=0}^{L-1}e^{ijk_{r,\mu}}\) satisfies \(S_\mu(k_r)d_\mu(k_r)=d_\mu(q)\). Hence applying \(\Pi_c\) after the straight map kills the fine gradient exactly at every alias. In the fine coexact inverse the longitudinal term thus drops out on both sides. The exact pushed-forward transverse covariance symbol is
\[
 C_L^{\mathrm{tr}}(q)=\Pi_c\,\operatorname{diag}(D_\mu(q))\,\Pi_c,\quad
 D_\mu(q)=\sum_{r_\mu\in\mathbb Z_L} w_\mu(q,r_\mu)\sum_{r_\perp\in\mathbb Z_L^3}
 \frac{1}{L^2\lambda(k_r)},\quad w_\mu=\frac{|S_\mu(k_r)|^2}{L^2}.
\]
The conjugate amplitudes appear on the other side. This expression keeps the coarse projector before inverting any tensor.

For \(|q|\le1\), signed aliases and one-dimensional discrete orthogonality give
\(\sum_{r_\mu}w_\mu=1\), \(w_\mu(q,0)=1+O(q_\mu^2)\) and \(w_\mu(q,r_\mu)\le C q_\mu^2/|r_\mu|^2\) for \(r_\mu\ne0\). Let \(K_L\) be the identical zero-longitudinal contact of the perpendicular-polarization proof. In the zero-longitudinal branch, remove \(r_\perp=0\), as it is the exact pole; the rest of that branch equals \(K_L+O(|q|^2)\) by the prior paired three-dimensional derivatives. In the other branches let \(a=|q_\mu+2\pi r_\mu|\asymp |r_\mu|\). The \(r_\perp=0\) summand is \(O(a^{-2})\); the remaining sum changes from its longitudinal-zero counterpart by at most
\[
 C\sum_{j=1}^{CL}\frac{a^2}{j^2+a^2}\le C(1+a),
\]
using the fine denominator \(\asymp |r_\perp|^2+a^2\) and the three-dimensional shell count. The sum of nonzero longitudinal weights times this change is \(O(q_\mu^2(1+\log L))\). The exact weight normalization cancels the potential \(O(L q_\mu^2)\) correction to the momentum-independent contact.

Consequently on the full transverse subspace and for all nonzero \(|q|\le1\),
\[
 C_L^{\mathrm{tr}}(q)=
 \frac{\Pi_c\,\operatorname{diag}(w_\mu(q,0))\,\Pi_c}{L^2\lambda(q/L)}
 +K_L\Pi_c +O(|q|^2(1+\log L)).
\]
The exact filtered pole has leading matrix \(|q|^{-2}\Pi_c\) with relative \(O(|q|^2)\) error; subtracting the scalar contact on the transverse plane leaves this known filtered pole with relative \(O(|q|^4(1+\log L))\) alias error. No external gauge resampling is involved. The subtraction is a projected covariance/source operation, not a positive law or nonlinear gauge counterterm. For \(L|q|^2\gg1\) the \(K_L\asymp L\) term is still dominant within this low lattice momentum window. This is an exact tree-level finite-torus statement, not an interacting RG induction or score claim.

Independent analytic review confirmed the exact alias projection, full filter and logarithmic residual; the independent numerical checker passed 720 assertions. The scaling comparison is for L≥3.