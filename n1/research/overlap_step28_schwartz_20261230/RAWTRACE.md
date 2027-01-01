# From the radial jet to the physical mixed trace

[Local Hessian](WILSONFACE.md) · [Mixed trace](GLUON.md) · [Regulator](REGULATOR.md)

Let \(f\) be [`total`](ChargeLimit/GLPrice.lean). In physical
coordinates the mass is \(\mu\), the incoming momentum is \(k\),
the external momentum is \(t e_j\), and the mixed trace is
\(f(1,\mu,k,t)\). The zero radial chart was used to compute the
homogeneous coefficient. The [scaling theorem](ChargeLimit/GLPhysical.lean)
connects the two calculations for any \(r\ne0\):
\[
 \frac12\partial_t^2 f(1,rh,ru,0)=r^{-4}P(r,h,u).
\]
Here \(P\) uses the normalized transfer \(s=t/r\).
No independence of chart is assumed.

An admissible [change](ChargeLimit/GLChange.lean) obeys
\(R a=r\), \(H^2=a^2h^2\) with nonzero scale \(a\).
For each row in the table an insertion of order \(n=0,1,2\)
transforms with factor \(a^{d-n}\) on changing
\((r,h,u,w)\) to \((R,H,au,aw)\).

| operator | degree \(d\) |
|---|---|
| [covariant gradient](ChargeLimit/GLChangeGradient.lean) | 1 |
| [Wilson Hessian](ChargeLimit/GLChangeWilson.lean), ghost, [completed vector](ChargeLimit/GLChangeCompletion.lean) | 2 |
| [dimensionless regulator and finite sum](ChargeLimit/GLChangeCompletion.lean) | 0 |
| [ghost inverse](ChargeLimit/GLChangeInverse.lean), [flat vector inverse](ChargeLimit/GLChangeVectorInv.lean) | −2 |

The [ordered product](ChargeLimit/GLMultiply.lean) adds degrees while
the adjoint preserves real weights. The [mixed trace](ChargeLimit/GLChangePrice.lean)
therefore transforms by \(a^{-2}\). The second Taylor coefficient
contributes another \(a^{-2}\). Taking \(R=1,a=r\) gives the
physical formula. Taking \(a=1,H=-h\) gives exact mass reflection of
the coefficient, even at the radial origin.
