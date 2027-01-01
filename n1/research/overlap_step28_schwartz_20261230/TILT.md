# Linear readings and exceptional configurations

[Weighted covariance](NEUMANN.md) · [Verification](VERIFY.md)

Keep the finite cube notation with \(M=1\) and \(H_V\ge\kappa I\),
\(\kappa>0\). The results below are in `ChargeLimit.Brascamp.Mesh`.
No constant here depends on a mesh or on the values of the density
outside the cube.

For each real linear functional \(L\), all \(t,a\in\mathbb R\),
[`Lower.laplace`](ChargeLimit/TiltGaussian.lean) gives
\[
  \mathbb E e^{tL-a}
   \le \exp\left(t\mathbb E L-a+
         \frac{t^2}{2\kappa}\sum_i L(e_i)^2\right).
\]
The [tilted Hessian](ChargeLimit/TiltLinear.lean) is unchanged.
[Compact differentiation](ChargeLimit/TiltDerivative.lean) gives the
[first two logarithmic derivatives](ChargeLimit/TiltPartition.lean)
of the partition function with potential \(V-tL\). They are the
tilted mean and variance. The uniform Poincaré bound and an elementary
quadratic majorant give the displayed estimate for both signs of \(t\).

When each coordinate has mean zero, [`Lower.square`](ChargeLimit/TiltCoord.lean)
gives \(\mathbb E x_i^2\le1/\kappa\). For \(a>0\), with \(d=|I|\),
[`Lower.tail` and `Lower.excursion`](ChargeLimit/TiltTail.lean) give
\[
  \mathbb P(\|x\|_\infty\ge a)\le 2d\,e^{-\kappa a^2/2},
  \qquad |\mathbb E F|\le 2d\,C e^{-\kappa a^2/2}.
\]
Here the second estimate is for any signed integrable \(F\) bounded
in absolute value by \(C\) on the closed cube and zero for
\(\|x\|_\infty<a\) there. The proof uses the
[sum of two exponential tests per coordinate](ChargeLimit/TiltExcursion.lean).
No independence hypothesis enters. For a lattice application, centering,
convexity and agreement with the reference integrand on the smaller
cube must all be checked.
