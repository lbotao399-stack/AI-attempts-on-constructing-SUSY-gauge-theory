# Enclose the heavy folded midpoint mark with ordinary native integer clocks

Use the original heavy clock \(m=-1/2,\beta=4\log N,t=N/3\), the normalized physical AP midpoint spectrum, complete \(E,B\), and the folded spin convention in the [folded midpoint cone](WARD_HEAVY_FOLDED_MIDPOINT_CONE.md). This gives linear and interval suppliers for its measured midpoint diagonals using only the original transfer Grams at unshifted integer sites. This is an algebraic enclosure of the actual native data, not evaluation of the interacting Haar integrals.

## Ordered-pair normalization

Let \(t_0=N/2\) (possibly half-integral) and let \(dM_s\) denote the real electric–magnetic PSD measure in folded spin \(s\) at the common midpoint, *without* the derivative factor and including both coherent orientations. If \(dM=dM_++dM_-\), \(d\Gamma=dM_+-dM_-\), their polarized clocks satisfy (convention: the dominant \(t<t_0\) orientation has derivative multiplier \(-\sinh\omega\) and gamma eigenvalue \(s\))
\[
 G_r=\tfrac12[C(t_0-r)+C(t_0+r)]
     =\int\cosh(r\omega)dM,\qquad
 D_r=-\tfrac12[C_\gamma(t_0+r)-C_\gamma(t_0-r)]
     =\int\sinh(r\omega)d\Gamma .
\]
Indeed the two arc factors are proportional to \(e^{\pm r\omega}\), and the reversed gamma sign multiplies the reversed arc. Here \(C,C_\gamma\) are original unmixed or real mixed clock matrices with identity/gamma_0 output projectors. Zero-gap pairs, if present, contribute to \(G_r\) but never to \(D_r\) or \(H_s\); they can be included in \(dM\) without assigning a sign. The target midpoint matrices are \(H_s=\int\sinh\omega\,dM_s\), hence \(H_{\rm sum}=\int\sinh\omega\,dM\) and \(H_{\rm dif}=\int\sinh\omega\,d\Gamma\), and \(H_s=(H_{\rm sum}+sH_{\rm dif})/2\). All inputs below are from one physical AP transfer with its same vacuum and spin marks.

## Even cutoff: one exact gamma difference and two norm moments

For even \(N\), put \(q=\sinh\omega\), \(C_0=G_0\), and
\[
 A=(G_2-G_0)/2=\int q^2dM,\qquad
 B=(G_4-4G_2+3G_0)/8=\int q^4dM .
\]
The spin difference is exactly \(H_{\rm dif}=D_1\), the negative ordinary centered gamma stencil (the ordinary unpolarized derivative instead vanishes). For every scalar \(a>0\), matrix inequalities
\[
 \frac{3}{2a}A-\frac{1}{2a^3}B
 \ \preceq\ H_{\rm sum}\ \preceq\
 \frac a2 C_0+\frac{1}{2a}A
\]
follow pointwise from
\[
 q-\frac{3q^2}{2a}+\frac{q^4}{2a^3}
   =\frac q2(q/a-1)^2(q/a+2)\ge0,\qquad
 \frac a2+\frac{q^2}{2a}-q=\frac{(q-a)^2}{2a}\ge0 .
\]
Fixed rational \(a\) gives verifiable rational linear constraints even if the measured clocks are intervals. For one scalar diagonal, optimizing independently gives
\[
 A^{3/2}/\sqrt B\le H_{\rm sum}\le\sqrt{C_0 A},
\]
with zero case \(A=0\) yielding \(H_{\rm sum}=0\). For only these three moments the lower endpoint is attained on \(\{0,\sqrt{B/A}\}\) with positive mass \(A^2/B\) on the second atom and the remaining mass at zero. The upper bound is a supremum: for \(\mu=A/C_0,\sigma^2=B/C_0-\mu^2>0\), the two values of \(q^2\) can be \(\mu-\sigma^2/(R-\mu),R\), with high-atom probability \(\sigma^2/((R-\mu)^2+\sigma^2)\) and \(R\to\infty\). The degenerate case is one atom. Sharpness just for these scalar moments makes no assertion about matching the extra gamma data or physical Wilson source amplitudes.

## Odd cutoff: only the integer sites adjacent to its half-integral midpoint

For odd \(N\), use \(q=\sinh(\omega/2)\), \(d\widetilde M=\cosh(\omega/2)dM\). Then
\[
 C_0=G_{1/2},\quad
 A=(G_{3/2}-G_{1/2})/4,\quad
 B=(G_{5/2}-3G_{3/2}+2G_{1/2})/16
\]
are the zeroth, second and fourth \(q\)-moments of \(d\widetilde M\), since the ratios of \(\cosh(r\omega)\) to \(\cosh(\omega/2)\) are \(1,\ 1+4q^2,\ 1+12q^2+16q^4\). Here \(H_{\rm sum}=2\int q\,d\widetilde M\), so double the displayed even bounds in these new moments. The two gamma readings at the same genuine integer sites supply
\[
 D_* = 2D_{1/2}+\tfrac14(D_{3/2}-3D_{1/2}),\qquad
 -B/4\preceq H_{\rm dif}-D_*\preceq B/4 .
\]
Indeed \(D_*\) integrates \(2q+q^3\) against \(d\Gamma\). Its error relative to \(2q\sqrt{1+q^2}=\sinh\omega\) is nonnegative pointwise, with
\[
 0\le 2q+q^3-2q\sqrt{1+q^2}
    =\frac{q^5}{2(1+q^2/2+\sqrt{1+q^2})}
    \le q^5/4\le q^4\cosh(\omega/2)/4 .
\]
Now \(-dM\preceq d\Gamma\preceq dM\) gives the Loewner interval without a signed subtraction estimate. This does not replace the half-integral transfer power by an integer site: it rigorously brackets the transfer-defined folded midpoint quantity *from* native integer-time data.

The integer sites in both prescriptions fit strictly inside the physical transfer arcs at every admitted cutoff \(N\ge36\). Keep \(H_s\succeq0\) and impose these matrix constraints concurrently with the exact folded midpoint cone, and leave unmeasured cross entries as variables; only diagonal ordinary clock data already give diagonal enclosures. More ordinary clocks can add polynomial majorants or minorants in \(q^2\) to the same program, but no extra spectral operator evaluation is needed for the displayed first certificate. The identities and pointwise odd remainder inequality passed 4,096 exact rational checks in \(e^{\omega/2}\), including zero gap. No actual interacting ordinary-clock values or unrestricted Ward sign have been established.


## Exact joint compact alternative, if a larger certificate is justified

The same input data also give a small exact abstract closed-measure cone that avoids the odd Taylor remainder. At even cutoff put \(x=e^{-\omega}\), \(d\Sigma_s=x^{-4}dM_s\). Finiteness follows from the already used \(G_4\). For \(r=0,1,2,4\), \(G_r=\tfrac12\int(x^{4-r}+x^{4+r})d\Sigma_{\rm sum}\) and \(D_r=\tfrac12\int(x^{4-r}-x^{4+r})d\Sigma_{\rm dif}\). In either spin \(H_s=\tfrac12\int(x^3-x^5)d\Sigma_s\).

At odd cutoff put \(x=e^{-\omega/2}\) and \(d\Sigma_s=x^{-5}dM_s\); \(G_{5/2}\) proves finiteness. For \(r=1/2,3/2,5/2\), replace the clock polynomials above by \((x^{5-2r}\pm x^{5+2r})/2\) and use \(H_s=\tfrac12\int(x^3-x^7)d\Sigma_s\). Thus the two separate branch matrix Hausdorff cones through degree 8 or 10, coupled only by the original sum and gamma difference clock reads, jointly constrain all \(H_s\). They have exactly the known midpoint clocks as linear constraints. This is a conservative closure at compactified endpoints (in particular \(x=0\) is an infinite-energy endpoint), not a finite Wilson realization claim. The lower-degree enclosure above has cheaper Loewner certificates. Both are genuinely native-data approaches rather than a new direct nonlocal measurement.
