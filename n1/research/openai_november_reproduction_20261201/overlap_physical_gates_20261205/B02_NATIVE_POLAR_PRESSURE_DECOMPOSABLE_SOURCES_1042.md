# Pointwise polar pressure and determinant-volume bounds for actual source rows

This gives a geometry-free proof of the bare gauge/physical partition mismatch for the literal adjoint overlap normalization, plus a sharper bound for decomposable ordered source coefficients. It complements the independent low-action trial-mode proof in this packet. It does not transfer the saturated four-slot reflected error to physical units.

Let \(n\) be the full fine complex spin-color-site dimension, and write the actual negative-mass Wilson matrix as \(A=VS\), \(S=(A^\dagger A)^{1/2}\), on its admitted gap domain. The ordinary overlap in these conventions is \(D=(I+V)/2\). Indeed for \(H=\Gamma A\), one has \(H^2=A^\dagger A\) and \(V=\Gamma\operatorname{sign}H\). Let \(M\ge\|A\|\) be the fixed-stencil bound and \(b\ne0\) the coefficient multiplying the Wilson hopping projections \((I\mp\gamma_4)/2\). On every admitted field and for even temporal size at least four,
\[
2 b^2 n \le \|A-A^\dagger\|_{\mathrm{HS}}^2
 \le 4 M^2\|V-I\|_{\mathrm{HS}}^2 .
\]
For the lower bound the forward and backward temporal shifts occupy two disjoint sets of off-diagonal spin-color site blocks. In \(A-A^\dagger\) each is \(\pm b\gamma_4\) times the unitary adjoint temporal transporter, including the actual AP crossing sign, so its squared Frobenius norm is \(b^2\) times the spin-color dimension. Spatial blocks cannot coincide with temporal blocks. Sum over sites. The upper bound is the triangle inequality in \(A-A^\dagger=(V-I)S-S(V^\dagger-I)\). No weak-field assumption, absolute-measure comparison or spectral counting is used.

For the actual \(D_m=(1+m)I/2+(1-m)V/2\) and \(0\le m\le m_*<1\),
\[
 I-D_m^\dagger D_m=\tfrac{1-m^2}{4}(V-I)^\dagger(V-I),\qquad
 \operatorname{tr}(I-D_m^\dagger D_m)\ge c_m n,\quad
 c_m=\frac{(1-m^2)b^2}{8M^2}.
\]
The singular values lie in \([0,1]\) by the convex unitary formula, and the unitary charge form \(C\) does not change them. Applying \(1-x\le e^{-x}\) to the squared singular values gives \(|\operatorname{Pf}(CD_m)|\le e^{-c_m n/4}\). At zeros this is automatic and does not require an inverse. As a result the actual positive vacuum satisfies \(Z_{\mathrm{phys}}/Z_g\le e^{-c_0 n/4}\) at \(m=0\), before or after conditioning on *any* gauge event of nonzero gauge mass. A globally renormalized normalization leaves the issue unchanged if the actual saturated source and vacuum are transformed consistently.

## Decomposable source bound, without an exterior-coordinate count

Let \(r\) be the even number of ordered source rows \(\ell_i\) in the original Berezin volume, and write \(\operatorname{Vol}(\ell)=\sqrt{\det[\langle\ell_i,\ell_j\rangle]}\). If the rows are dependent their ordered product vanishes. Otherwise complete an orthonormal basis of their row span to a unitary change of Grassmann coordinates. The ordered product becomes the product of the first \(r\) coordinates times a coefficient of modulus \(\operatorname{Vol}(\ell)\); the full-volume Jacobian has modulus one. The residual coefficient of the original Gaussian is exactly the Pfaffian of the complementary \((n-r)\)-dimensional compression \(B_Q=Q^T CD_m Q\), with \(Q\) an \(n\) by \(n-r\) isometry. In this calculation \(Q^T\) is a norm-one partial isometry even for complex coordinates, since \(Q^T\overline Q=I\). Each ordered compression singular value is bounded by the corresponding full singular value (the min-max characterization of approximation numbers, under left and right contractions). Thus \(|\operatorname{Pf}B_Q|\le\prod_{j=1}^{n-r}s_j(D_m)^{1/2}\), singular values ordered descending. At most \(r\) units of trace deficit can be lost by restricting this product. For the original decomposable row coefficient one obtains
\[
 |P_{\ell_1,\ldots,\ell_r}(U)|\le
  \operatorname{Vol}(\ell)\,
     \exp[-(c_m n-r)_+/4] .
\]
This improves a binomial coordinate estimate for a *single decomposable word*. Sums have the corresponding sum of volumes triangle bound; no control of an extensive superposition follows. The argument is pointwise even for rows depending on \(U\) and passes through singular \(D\). For fixed degree or \(r=o(n)\), the uniform exponential factor remains; for the dual-top probe leaving four slots, \(r=n-4\), no useful factor survives.

These are upper bounds in gauge units. They supply neither a matching lower bound on \(Z_{\mathrm{phys}}\) at the same exponential rate nor a bound on the physically normalized negative part. A future B02 proof needs a reflected comparator whose original numerator keeps compatible fermionic weights or an exact conditional cancellation; multiplying the scalar gauge envelope by a polynomial constant will not suffice.
