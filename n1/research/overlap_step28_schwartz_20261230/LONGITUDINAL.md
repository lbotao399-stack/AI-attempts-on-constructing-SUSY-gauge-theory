# An exact longitudinal check at finite amplitude

[Real paths](REALWAVE.md) · [Unsubtracted transverse result](HOLONOMY.md) · [AP gauge transform](WAVES.md)

Suppose there is a real periodic scalar \(g\) such that every link
angle is \(g(x)-g(x+e_a)\). For every charge \(c\) let \(U_c\) be
multiplication by \(\exp(i\ell_c g)\) in the periodic Fourier basis.
Use \(U_c\) on scalars and its four copies on vector fields. Then
\[
 U_c^*G(t)U_c=G(0),\qquad U_c^*Q(t)U_c=Q(0)
\]
with the corresponding dimensions. [GWFinish](ChargeLimit/GWFinish.lean)
proves these as exact matrix equalities. The determinants are
[unchanged and nonzero](ChargeLimit/GWWard.lean) for any nonzero real
mass. The full background inverse is included.

* [GWFourier](ChargeLimit/GWFourier.lean) proves unitarity and the
  site multiplication rule. [GWCharacter](ChargeLimit/GWCharacter.lean)
  keeps periodic wrap at every forward shift.
* [GWPure](ChargeLimit/GWPure.lean) telescopes each prefix of a face.
  The full plaquette angle is zero. [GWIdentity](ChargeLimit/GWIdentity.lean)
  reduces each ordered pair in the Wilson Hessian to the two endpoint
  phases at the **stored** link origins.
* The resulting [rank-one terms](ChargeLimit/GWEdge.lean) conjugate to
  their flat values. [GWWilson](ChargeLimit/GWWilson.lean) sums these
  terms for the Hessian and gradient. [GWInverse](ChargeLimit/GWInverse.lean)
  handles the ghost inverse and mass copies.

For either real longitudinal first harmonic at \(N>1\), a periodic
primitive exists for every seam. [ward](ChargeLimit/GWWard.lean)
gives zero change of the gauge reference and exact equality of the
gluino integrals on the very same finite path, at every amplitude.
[longitudinal_loop](ChargeLimit/GWCancellation.lean) consequently
proves the full longitudinal trace sum vanishes. A uniform link
background can have nontrivial holonomy, which is why the
[constant-mode argument](HOLONOMY.md) required a separate proof.
