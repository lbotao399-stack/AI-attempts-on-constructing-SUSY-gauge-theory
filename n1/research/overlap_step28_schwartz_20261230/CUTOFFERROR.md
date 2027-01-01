# Transferring the Hessian through the true cutoff

[Actual integral](ACTUAL.md) · [Reference decay](BOXRESPONSE.md) · [Cube tails](WALL.md) · [Verification](VERIFY.md)

Fix a choice from [`BoxLaw.setup`](ChargeLimit/SealSetup.lean).
Use \(Q=Q_r\) for the confined integral and \(P=Z_r\) for the
reference one. Their integrands agree on \(\|X\|_\infty<a\) with
\(a>0\) independent of \(N\). Define
\[
  \epsilon=270N^4 e^{-a^2\beta/2048},\qquad s=1080M\beta N^4 .
\]
The local bound \(M\ge1\) depends on the cutoff.
For \(\beta\ge 1\), [`Region.mass_error`](ChargeLimit/FringeRetain.lean)
proves \(|Q(0)/P(0)-1|\le\epsilon\).
For \(\epsilon\le1/2\),
[`Setup.comparison`](ChargeLimit/FringeComparison.lean) proves
\[
 |H_{-\log Q}(0)[Y,Z]-H_{-\log P}(0)[Y,Z]|
 \le 36s^2 \|Y\|_\infty\|Z\|_\infty\,\epsilon.
\]
The bound allows independent directions. `Setup.entry_bound`
specializes it to coarse matrix entries after Schur subtraction,
using the uniform sup bound on their minimizing extensions.

* [Color rotations](ChargeLimit/FringeSpin.lean) preserve both
  translated integrals. Their four linear actions sum to zero.
  Thus both [first derivatives vanish](ChargeLimit/FringeStationary.lean)
  and each logarithmic Hessian needs just one quotient.
* The compact [local estimates](ChargeLimit/FringeTile.lean) charge
  at most one for each undifferentiated cutoff. A derivative of order
  \(j\le3\) of either [ambient weight](ChargeLimit/FringeWeight.lean)
  has norm at most \(6s^j\) times the uncut weight there, on the
  unit cube. Each Haar cosine contributes its value to the product,
  even in the derivative bound.
* [`Setup.tail_second`](ChargeLimit/FringeTail.lean) divides both
  integrals by \(P(0)\). Their difference is a signed expectation
  supported outside the plateau. Applying `Region.excursion` controls
  it by \(12s^2\|Y\|_\infty\|Z\|_\infty\epsilon\).
  [The ratio comparison](ChargeLimit/FringeRatio.lean) also charges
  the change of denominator.

The cost of the transfer is uniform over distance. Spatial decay
comes from the reference part. At logarithmic coupling one must
still pay the volume factor in any absolute row sum.
