# Free inverse and two transfers for the vector and ghost reference

[Classical kinetic normalization](TREE.md) · [Fourier conventions](DISPERSION.md) · [Verification](VERIFY.md)

This part studies a separate gauge reference determinant with a massive
completion. It addresses the annular calculation described in
[the bare reference analysis](../dot_actual_bare_gauge_determinant_kinetic_chronological_sources_20261231/T12-actual-bare-fine-reference-annulus-kinetic-log-coefficient-dec31.md).
The two-link one-step cost in [DIRECT](DIRECT.md) integrates a
different constrained fiber.

Take incoming momentum \(k=ru\), external transfer \(q=rw\), mass
\(\mu=rh\). A block of differential order \(d\) with \(n\) background
insertions is divided by \(r^{d-n}\). Write
\[
 D_a=\frac{e^{ir u_a}-1}{r},\qquad d_0=\sum_a |D_a|^2,\qquad
 G=R^*R+h^2 I,\quad T=h^2G^{-1},\quad S=I+T+T^2+T^3.
\]
Here \(R\) denotes the rescaled covariant gradient with unscaled
action \(f(x)-\mathrm{Ad}(U_a(x)) f(x+e_a)\).
The Cartan charge \(\ell\) gives the derivative of the adjoint action
as \(i\ell\). [`grad`](ChargeLimit/GLGradient.lean) retains the
outgoing neighbor phase in both variations. At zero field \(R=-D\).
The completion added to the vector Hessian is
\[
 R S^2 R^*+h^2(T^3\otimes I_4).
\]

* The [forward difference](ChargeLimit/GLDifference.lean) extends
  smoothly through zero with value \(iu_a\).
  [`diff_sum`](ChargeLimit/GLLap.lean) gives the exact lattice
  Laplacian and [`bare_eq`](ChargeLimit/GLMaxwell.lean)
  contracts the oriented faces to \(d_0 I-DD^*\).
* In [the transfer product](ChargeLimit/GLJet.lean), the mixed
  derivative contains both intermediate momenta \(u+w\) and
  \(u-w\). [`inverse_rules`](ChargeLimit/GLInverseLaw.lean)
  verifies the inverse product through mixed order. The
  [completion](ChargeLimit/GLInverse.lean) keeps all three
  nonconstant powers of \(T\). At \(h=0\) the differentiated
  completion [reduces to](ChargeLimit/GLOff.lean) the gradient
  square, including its derivatives.
* At zero field set \(T_0=h^2/(d_0+h^2)\),
  \(A=d_0+h^2T_0^3,\ B=(1+T_0+T_0^2+T_0^3)^2-1\).
  [`free_inverses`](ChargeLimit/GLPrincipal.lean) gives the
  exact inverse
  \[
   (A I + B DD^*)^{-1}
     =A^{-1}\left(I-\frac B{A+B d_0}DD^*\right).
  \]
  If \(h\ne0\), or \(u\ne0\) and \(|r u_a|<2\pi\) for all \(a\),
  [both denominators are positive](ChargeLimit/GLMass.lean).
  [`good_vector`](ChargeLimit/GLGood.lean) and
  [`works_completion`](ChargeLimit/GLResolve.lean) prove smoothness
  at zero external momentum throughout these charts.

These are matrix identities and regularity statements for the
reference operator. They do not identify its determinant with an
entire renormalization step.
