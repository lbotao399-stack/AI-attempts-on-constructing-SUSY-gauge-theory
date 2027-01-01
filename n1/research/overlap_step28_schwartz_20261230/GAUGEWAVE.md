# The first correction on the transverse wave

[Exponential bound](LOCALRESPONSE.md) · [Massless logarithm](SCREENING.md) · [Normalization](WAVES.md) · [Verification](VERIFY.md)

Fix an admissible cutoff and \(i\ne j\). For the two-link hard
blocking, consider the first corrections
\[
 g_N=\frac{G_N^c[A_c,A_c]+G_N^c[A_s,A_s]}{2C_N},\qquad
 s_N=\frac{G_N^{\rm signed}[A_c,A_c]+G_N^{\rm signed}[A_s,A_s]}{2C_N}.
\]
These are the coefficients identified by the integrated
[exchange theorem](EXCHANGE.md), still in units of the bare Wilson
cost \(C_N\) on the MID lattice. [ToneStep](ChargeLimit/ToneStep.lean)
proves
\[
 |g_N|\le C,\qquad
 s_N=g_N-\mathcal L_{ij}/C_N=
       \frac{2}{3\pi^2}\log N+O(1),\qquad N\ge4 .
\]
`HardStep.signed_limit` takes the ratio to \(\log N\) along any
diverging sequence of periods. This is a **single** blocking step.
A sequence of successively transformed gauge measures requires a
separate analysis.

## How the gauge volume factor is removed

Let \(K(x,y)\) be the gauge Hessian evaluated on a pair of
third-color links in direction \(i\). The raw \(\ell^2\) estimate
would only give an \(O(N^4)\) numerator. Instead, keep the link
direction fixed and change the propagation direction.

* Both longitudinal inputs are exact gradients, including the
  periodic seam. [ToneWard](ChargeLimit/ToneWard.lean) uses the
  integrated Ward identity to annihilate each of them.
* Pairing cosine and sine then gives the [exact gauge sum](ChargeLimit/ToneSum.lean)
  \[
   \sum_{x,y}K(x,y)
   [\operatorname{Re}(\overline{a_j(x)}a_j(y))-
    \operatorname{Re}(\overline{a_i(x)}a_i(y))].
  \]
* With \(d\) the periodic distance between the fine crossing tails,
  the [phase change](ChargeLimit/ToneTravel.lean) in either direction
  has a representative bounded by \(hd/2\). Each loss of real
  correlation equals half the squared chord. Hence the absolute
  difference in brackets is at most \(h^2d^2/8\).
* The absolute [second row moment](ChargeLimit/ToneRow.lean)
  is bounded uniformly by some \(W\). Summing over \(x\)
  gives \(\pi^2 WN^2/2\) for the numerator. Since \(C_N\ge N^2\),
  [`GaugeWave.wilson`](ChargeLimit/ToneBound.lean) follows.

The argument compares the two wave directions using only the
periodic displacement and the Ward identity. It requires no
translation invariance of the matrix. The cutoff contribution is
included throughout.
