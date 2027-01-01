# Short-interval sampling for the massless overlap Pfaffian

[Guide](README.md) · [Application to Wilson integrals](ORBITPATCH.md) · [Free pressure](FREEENERGY.md) · [Complex perturbations](GAUGECHOICE.md) · [Haar comparison](BULK.md)

A lower bound for the normalized massless determinant has to accommodate
zeros. The [previous sampling argument](BULK.md) loses a constant in the
pressure per site even on shrinking angle balls. Here both the relative
determinant price and the volume penalty can tend to zero per site.

## Statement

Write $V=N^4$. On a ray of ordered Pauli angles $A$ let $p(t)$ be
the normalized massless Pfaffian of the link field obtained by
multiplying the angles by $t$, and $\rho=p(0)>0$ the free Pfaffian.
Use any of the four-cut antiperiodic boundary conventions in the
article. There are $r_*>0$ and $K>0$ independent of period and seam.
If $\|A\|_\infty\le r\le r_*$, define
\[
 n=1+\lceil K r^2 V\rceil,\qquad
 t_j=\frac{Dn+j}{(D+1)n}\quad(0\le j<n),\qquad D=1,2,\ldots .
\]
Then
\[
 \rho\le(48D)^n\max_j p(t_j)
     \le (48D)^n\sum_{j=0}^{n-1}p(t_j).
\]
The [first inequality](ChargeLimit/NearRay/GridLaw.lean) holds at
every seam. The file also gives the sum version on the article's
physical seam in the Haar coordinate layout. The grid is independent
of $A$ and lies in $[1-1/(D+1),1]$.

## Proof

1. Continue the Wilson kernel at complex amplitude $1+z$, $|z|<256$.
   A supremum bound controls the operator norm of the change and
   the slack in the inverse square-root series. Independently, each
   hopping layer has a total squared perturbation cost bounded by
   $C |1+z|^2 r^2 V$. The [complex estimate](ChargeLimit/NearRay/Complex.lean)
   combines the color trace cancellation and the relative
   Hilbert–Schmidt bound with $\log|\det(I+B)|\le
   \operatorname{Re}\operatorname{tr} B+\|B\|_{\rm HS}^2/2$
   (used in exponentiated form). For the determinant relative to
   the free one this proves [the disk estimate](ChargeLimit/NearRay/Radius.lean)
   \[
      f(-1)=1,\quad |f(z)|\le M=\exp(K r^2 V),\quad
      |f(t-1)|=p(t)^2/\rho^2\quad (0\le t\le1).
   \]
   The last equality uses the [physical slice](ChargeLimit/NearRay/Physical.lean).
   Holomorphy is required of the determinant, with no assumption of
   a logarithm throughout the disk.
2. The Taylor polynomial of degree $<n$ about $z=0$ has
   [errors](ChargeLimit/NearRay/Error.lean) bounded by $M/128^n$
   at $-1$ and $M/(128D)^n$ at the sample points $t_j-1$.
   For a polynomial on an integer grid, bound its value $m$ steps
   before the sample block by
   $(4D)^n(1+1/D)^m$ times the maximum on that block.
   The [induction](ChargeLimit/NearRay/Step.lean) uses the first
   forward difference, reducing degree and doubling the maximum,
   together with one step of translation. With gap $m=Dn$, the
   factor is at most $(12D)^n$. Thus the amplified sample remainder
   contributes at most $M(3/32)^n$ independently of $D$.
3. Since $M\le4^n$ and $n\ge1$, the two remainders total at most
   $1/2$. The [resulting determinant inequality](ChargeLimit/NearRay/Extrapolate.lean)
   implies the stated Pfaffian estimate with room in the constants.

## Integrating without selecting a good point

Let $f,g$ now denote nonnegative continuous densities supported in the
common group chart, with $f$ supported in the angle ball of radius $r$.
Suppose that $f(U(X))p(t)\le Cg(U(tX))$ for every $X$ in this ball
and $1-1/(D+1)\le t\le1$. Here $U(X)$ is the ordered coarse link
chart, $p(t)$ corresponds to $X$, and $C\ge0$.
The [Haar inequality](ChargeLimit/NearRay/Haar.lean) is
\[
 \rho \int f\,dU\le C\,B\int g\,dU,\qquad
 B=(48D)^n n \exp(12V/D).
\]
Indeed the [product of absolute cosines](ChargeLimit/NearRay/Jacobian.lean)
in the chart increases under contraction. The angular dimension is
$12V$, $t^{-1}\le1+1/D$, and the angular normalization cancels.
The sum over the common grid avoids any measurability issue.
In particular
\[
 \frac{\log B}V\le
 (K r^2+2/V)(1+\log(48D))+12/D.
\]
The [orbit comparison](ORBITPATCH.md) accounts for the small-angle
restriction and the change of the other density factors in the full
Wilson integral.
