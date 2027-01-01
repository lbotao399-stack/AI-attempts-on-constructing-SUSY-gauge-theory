# Full-zone logarithm and finite part of the regulated Wilson reference

[Four-link Hessian](WILSONFACE.md) · [Inverse](REGULATOR.md) · [Trace](GLUON.md) · [Physical scaling](RAWTRACE.md)

## Statement

Let \(Q=[-\pi,\pi]^4\), \(V=(2\pi)^4\), \(i\ne j\),
\(L\ge1\) real, \(\mu=1/L\). Form the vector and ghost blocks from
the Wilson action and the finite massive completion as in the links
above. Write \(f\) for the mixed trace with the three adjoint charges
and weights \(1/2,-1\). We study
\[
  J_{ij}(L)=V^{-1}\int_Q
  \left.\tfrac12\partial_t^2 f(1,\mu,k,t)\right|_{t=0}\,d^4k .
\]
This definition takes the Taylor coefficient in the external momentum
inside the integral. The two background amplitudes have already been
differentiated. No finite momentum replacement of \(\partial_t^2\)
is made.

[`VectorLoop.expansion`](ChargeLimit/GLTheorem.lean) gives a real
\(C>0\) independent of \(L\) such that
\[
 \left|J_{ij}(L)-
 \left(-\frac{11}{3\pi^2}\log L+c_{ij}\right)\right|\le C/L.
\]
The same file proves the subtracted limit and, for every real \(a>0\),
\[
 \lim_{L\to\infty}[J_{ij}(aL)-J_{ij}(L)]
       =-\frac{11}{3\pi^2}\log a .
\]
The proof covers the entire cube and derives a subtraction constant for
this specific regulator. It does not transfer the logarithm to a tower
of effective actions. In particular the [two-link result](DIRECT.md)
integrates a different constrained gauge law.

## An absolutely convergent representation of the constant

Set \(P(r,h,u)=\partial_s^2 f(r,h,u,0)/2\), write
\(n(x)=x/|x|\) away from zero, and put
\[
 H(x)=P(0,0,n(x))/|x|^4,\qquad \sigma(x)=\max(1,|x|).
\]
Define the two integrands
\[
 \begin{split}
 A(k)&=\frac{P(|k|,0,n(k))-P(0,0,n(k))}{|k|^4},\\
 B(x)&=\frac{P(0,\sigma(x)^{-1},x/\sigma(x))}{\sigma(x)^4}
        -\mathbf1_{|x|\ge1}H(x).
 \end{split}
\]
Then [`finitePart`](ChargeLimit/GLExpansion.lean) is
\[
 c_{ij}=V^{-1}\left(\int_Q A(k)\,dk+\int_{\mathbb R^4} B(x)\,dx+
             \int_{Q\cap\{|k|>1\}}H(k)\,dk\right).
\]
[Both finite parts](ChargeLimit/GLFiniteParts.lean) are absolutely
integrable. The point \(k=0\) is a null set. Values there in formulas
with a zero denominator follow the field convention in Lean.

## Quantitative estimates

For \(\rho=\max(|k|,1/L)\), let \(u=k/\rho,\ h=1/(L\rho)\).
The [physical integrand](ChargeLimit/GLRegions.lean) equals
\(P(\rho,h,u)/\rho^4\). The compact set in
[GLChart](ChargeLimit/GLChart.lean) imposes \(r\in[0,2\pi]\),
\(h\in[0,1]\), \(\|u\|\le1\), \(|r u_a|\le\pi\) and
\(h=1\) or \(\|u\|=1\). It includes the origin of the massive cap.
Writing \(g(r,h,u)=P(r,h,u)-P(0,h,u)\), the
[uniform estimates](ChargeLimit/GLJointError.lean) give
\[
 |P|\le K,\quad |g|\le Kr,\qquad
 |P(r,h,u)-P(r,0,u)|\le Kh^2,\quad
 |g(r,h,u)-g(r,0,u)|\le Krh^2 .
\]
The last two bounds require \(\|u\|=1\). The second-order gain
in \(h\) follows by differentiating mass reflection, including for
the first radial derivative.

Replace \(A(k)\) by \(A_L(k)=g(\rho,h,u)/\rho^4\).
For \(M(x)=|x|^{-3}\) inside the unit ball and \(|x|^{-5}\)
outside, [the hard error](ChargeLimit/GLHardError.lean) satisfies
\[
 |A_L(k)-A(k)|\le 2 K L^3 M(Lk) \quad (k\ne0,\ k\in Q).
\]
The [soft estimate](ChargeLimit/GLSoft.lean) gives
\(|B(x)|\le K/|x|^6\) for \(|x|\ge1\), hence
\(L^4|B(Lk)|\le (K/L)M(k)\) outside \(Q\).
The majorant is [integrable](ChargeLimit/GLMajor.lean).
The [exact split](ChargeLimit/GLBandIntegral.lean) leaves just the
fixed outer integral and the homogeneous annulus
\(1\le |x|\le L\). Its [angular integral](ChargeLimit/GLAngular.lean)
is \(V(-11/(3\pi^2))\log L\). Integrating both errors proves the
claim with \(3K\int M/V\) as an admissible error multiplier.
