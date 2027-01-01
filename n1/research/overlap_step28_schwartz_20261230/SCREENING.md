# The bare massless logarithm from the overlap integral

[Experiment and normalization](WAVES.md) · [AP quadrature](ANNULUS.md) · [Verification](VERIFY.md)

For the two real transverse profiles in [the experiment](WAVES.md),
let \(\mathcal L_{ij}\) be the **sum of the coefficients of \(t^2\)**
in the logarithm of the massless gluino integral relative to vacuum.
Let \(h=2\pi/N\) and \(C_N=N^4(2\sin(h/2))^2/8\). For fixed
\(i\ne j\), every \(N\ge4\) and every AP cut, the following estimates
hold with bounded errors uniform in both \(N\) and the cut.
\[
 \begin{aligned}
 h^2\mathcal L_{ij}&=-\frac{4\pi^2}3\log N+O(1),\\
 -\mathcal L_{ij}/C_N&=\frac{2}{3\pi^2}\log N+O(1),\\
 -\mathcal L_{ij}/(4C_N)&=\frac{1}{6\pi^2}\log N+O(1).
 \end{aligned}
\]
See `Infrared.logarithm` in [IRSum](ChargeLimit/IRSum.lean)
and `conventional`, `fourfold` and `limit` in
[IRLimit](ChargeLimit/IRLimit.lean). The last theorem allows an
arbitrary diverging family of periods and moving cuts. The two
units are \(S_W\) and \(4S_W\) on the same MID lattice. The sign
in the ratios comes from subtracting the logarithm in the action.

## Removing the zero of the symbol

The exact [two-hop formula](POLARIZATION.md) keeps both the polar
contact term and the bubble. To analyze their sum, write the
incoming momentum as \(p=ru\), the outgoing momentum as \(rv\),
and \(z_\ell=\exp(iru_\ell)\). Write \(\omega\) for the Wilson
radius and \(m\) for the Wilson mass function. Define
\[
 d_\ell=u_\ell\operatorname{sinc}(ru_\ell),\qquad
 b=\tfrac12\sum_\ell u_\ell^2\operatorname{sinc}^2(ru_\ell/2),\qquad
 D=\frac{(\omega+m)b+\sum_\ell d_\ell^2}{\omega+1}.
\]
Here \(\operatorname{sinc}(s)=\sin(s)/s\) with value \(1\) at zero.
[IRGap](ChargeLimit/IRGap.lean) and
[IRRegular](ChargeLimit/IRRegular.lean) give
\(\omega+m=r^2D\), \(D(0,u)=\|u\|^2/2\), and a smooth formula
for the inverse multiplied by \(r\). This choice avoids dividing
by \(\sum\sin^2 p_\ell\) at the doubler faces.

[IRScale](ChargeLimit/IRScale.lean) applies the rescaling to
\(r^2 K_i(ru,rv)\) before taking its limit. The contact term
has a remaining factor \(r\). Direct traces with the original
gamma matrices and the adjoint color generator, including
\(\operatorname{tr}L^2=-2\), give
\[
  K_i^{(0)}(u,v)=-2
       \frac{2u_i v_i-u\cdot v}{\|u\|^2\|v\|^2}.
\]
See [IRBubble](ChargeLimit/IRBubble.lean). The Majorana power
has already entered the log determinant, so there is no further
halving at this step.

## An error estimate down to the first shell

For an AP label \(x\), use \(\rho=\|x\|\ge1\), \(u=x/\rho\),
\(r=h\rho\), and \(\tau=1/\rho\). Write \(F_{ij}(r,u,s)\) for
the rescaled kernel with \(v=u+s e_j\). The compact region in
[IRDomain](ChargeLimit/IRDomain.lean) includes each full segment
\(|s|\le\tau\). In particular \(|rs|\le\pi/2\),
\(|ru_\ell|\le\pi\) and \(\|v\|\ge1/8\). For \(\tau>1/2\)
use the half-integer coordinate in a direction other than \(j\).
For smaller \(\tau\) the triangle inequality suffices.
See [IRAllowed](ChargeLimit/IRAllowed.lean).

Define \(\Delta_\tau f=(f(\tau)+f(-\tau))/2-f(0)\). Smoothness
throughout this region gives a Lipschitz estimate on the second
directional derivative. [IRUniform](ChargeLimit/IRUniform.lean)
then gives
\[
 \left|\Delta_\tau F_{ij}(r,u,\cdot)
   -\tfrac12\partial_s^2 F_{ij}(0,u,0)\tau^2\right|
 \le C(r+\tau)\tau^2 .
\]
The difference between the \(j\) and \(i\) Taylor coefficients
is exactly the angular polynomial \(H_{ij}(u)\) of
[the annulus theorem](ANNULUS.md).
[IRPoint](ChargeLimit/IRPoint.lean) consequently proves
\[
 \left|h^2(\Delta_j-\Delta_i)K_i(p,h)-H_{ij}(x)\right|
 \le C'\big(h\rho^{-3}+\rho^{-5}\big).
\]
The two sums cost \(O(hN)\) and \(O(1)\) respectively. Summing the
angular term gives the first claim. Finally
\(h^2 C_N=2\pi^4\operatorname{sinc}^2(\pi/N)\).
[IRScreen](ChargeLimit/IRScreen.lean) controls the cost of
this last replacement even after multiplication by \(\log N\).

A bounded remainder gives a slope after division by \(\log N\).
[The two-scale subtraction](APFINITE.md) strengthens this to
convergence of the finite part. Absolute summability of adjacent
errors and the interacting continuum limit are separate questions.
