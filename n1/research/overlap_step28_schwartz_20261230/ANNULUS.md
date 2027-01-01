# A four-dimensional AP midpoint theorem

[Finite response](WAVES.md) · [Verification](VERIFY.md)

Let \(x\) range over all four-dimensional half-integer labels
\(x_k=\ell(k)+1/2\) with the same centering as [the free Fourier
basis](FERMIGRID.md), so \(p_k=(2\pi/N)x_k\).
For \(i\ne j\) put
\[
  H_{ij}(x)=
  16\frac{x_i^4-x_i^2 x_j^2}{\|x\|^8}
  +\frac{4x_j^2-12x_i^2}{\|x\|^6}.
\]
The norm here is Euclidean. In [AnnLog](ChargeLimit/AnnLog.lean),
`Annulus.logarithm` proves that for some \(C>0\), for every \(N\ge4\),
\[
  \left|\sum_k H_{ij}(x_k)+\frac{4\pi^2}{3}\log N\right|\le C.
\]
[AnnErrors](ChargeLimit/AnnErrors.lean) also gives, at every positive period,
\[
  \sum_k\|x_k\|^{-3}\le32\pi^2 N,\qquad
  \sum_k\|x_k\|^{-5}\le96\pi^2.
\]

## Proof

* [Region](ChargeLimit/AnnRegion.lean) evaluates the four-dimensional
  radial density from the volume of the Euclidean ball.
  [Reflection](ChargeLimit/AnnReflection.lean) sends any vector to
  any other of the same length. Polarizing the fourth moments along
  the sum and difference of two orthogonal unit vectors and contracting
  gives the exact angular factors \(1/4,1/8,1/24\).
  The [integral](ChargeLimit/AnnFourth.lean) on \(1\le\|x\|\le R\)
  is consequently \(-4\pi^2\log R/3\).
* [Cells](ChargeLimit/AnnCells.lean) uses the product of half-open
  intervals \([\ell,\ell+1)\). The cells are disjoint, have measure
  one and contain no point farther than one from their center. Their
  union contains the ball of radius \(N/4\) for \(N\ge4\) and lies in
  the ball of radius \(2N\). This covers both parity conventions.
* The two error sums follow by comparison to
  \(2^m\max(1,\|x\|)^{-m}\) on each cell, with \(m=3,5\).
  Homogeneity and a fixed-annulus Lipschitz bound give
  [an error per cell](ChargeLimit/AnnLocal.lean) at most a constant
  times \(\|x_k\|^{-5}\) when \(\|x_k\|\ge2\).
  At the remaining cells the integrand is cut off below radius one
  and bounded directly. The same error bound then holds with a
  larger constant.
* The [boundary](ChargeLimit/AnnBoundary.lean) between the union
  of cells and the outer sphere costs at most
  \(48\cdot2\pi^2\log 8\), uniformly in \(N\).

This result treats the homogeneous sum. Identifying its role in the
massless response requires estimates on the difference between the
full two-hop kernel and its value after rescaling at the origin.
