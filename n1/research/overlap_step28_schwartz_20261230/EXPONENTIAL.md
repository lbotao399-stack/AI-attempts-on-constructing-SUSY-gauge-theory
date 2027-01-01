# A uniform exponential moment for odd nonlinear scores

[Reference cube](WALL.md) · [Reflecting gap](NEUMANN.md) · [Logarithmic band](LOGWINDOW.md) · [Verification](VERIFY.md)

Write \(n=N^2\), \(d=n^2\) and let \(u\) run over the \(135d\) free real
coordinates. Expectations use the Wilson cube law at the vacuum with its
actual free Haar factor. The hypotheses on the chart and \(\beta\) are
[`Region`](ChargeLimit/WallLaw.lean), including \(\beta\ge1\). Define
\[
 D=d+\beta\sum_i u_i^2,\qquad k=n+|F|+D/n .
\]
Suppose the scalar observable \(F\) is \(C^1\) at the closed cube, odd
under the constant half-turn about color 0, and satisfies, pointwise,
\[
 |F|\le K D,\qquad \sum_i|\partial_i F|^2\le K\beta D,\qquad K>0 .
\]
The exact hypotheses are [`Controlled`](ChargeLimit/PulseGap.lean).
For one explicit \(\theta=\theta(K)>0\), independent of \(\beta,N\),
[`Controlled.twice`](ChargeLimit/PulseControl.lean) and
[`Controlled.moment`](ChargeLimit/PulseMoment.lean) give
\[
 E[e^{2\theta F/n}+e^{-2\theta F/n}]\le5,\qquad
 E e^{\theta k/n}\le e(6+e^{128}).
\]
This second constant is intentionally loose.

## Why the scale is the square root of the volume

* [`Region.half`](ChargeLimit/RadialHalf.lean) applies the strong
  convexity estimate on the free section at its midpoint and uses
  monotonicity of \(-\log\cos\). It gives
  \(V(u)-V(u/2)\ge (D-d)/2048\).
  Halving the coordinates costs \(2^{135d}\) in the integral. Thus
  [`Region.radial`](ChargeLimit/RadialBudget.lean) proves
  \(E H\le1\), where \(H=\exp(D/2048-200d)\).
* Put \(s=\theta/n,\ f=e^{sF}-e^{-sF}\) and \(Y=f^2+2\).
  Reflection gives \(Ef=0\) exactly. The gap estimate bounds
  \((\beta/1024)(EY-2)\) by \(E|\nabla f|^2\).
  [`pulse_split`](ChargeLimit/PulseSplit.lean) splits at \(D=10^6d\).
  On the outer region, \(D e^{2s|F|}\le8192H\). Consequently
  \(D Y\le10^6d(Y+H)\) on the full cube. The chain rule and the
  [choice of rate](ChargeLimit/PulseRate.lean) bound the gradient cost by
  \((\beta/2048)(EY+1)\). This proves the first assertion. The second
  follows by \(e^{x+y}\le e^{2x}+e^{2y}\) and the radial bound.
* For \(a>0\), let \(h=\min(1,\max(0,4\|u\|/a-1))\) and
  \(J=\max(k,dh)\). For all \(N\ge2,\ \beta\ge C_a\log N\),
  [`fourth_moment`](ChargeLimit/PulseMajor.lean) gives a continuous
  majorant \(G\) with \(EG\le e(6+e^{128})+1\) and
  \[
   J^4 e^{\theta k/(2n)}\le (1+(8/\theta)^4)n^4 G .
  \]
  Here \(J\ge d\) if \(\|u\|\ge a/2\), permitting four derivatives
  of a product of order \(d\) cutoff factors away from its plateau.
  The additional term \(n^8h\) in \(G\) has expectation at most one
  by the [excursion estimate](ChargeLimit/PulseShade.lean).

The rate for the observable uses only the two pointwise inequalities
and parity above. No concentration of the unknown signed continuum
law enters these bounds.
