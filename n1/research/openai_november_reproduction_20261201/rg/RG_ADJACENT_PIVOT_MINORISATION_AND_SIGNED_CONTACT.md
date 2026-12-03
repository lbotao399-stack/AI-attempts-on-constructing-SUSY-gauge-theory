# Correlated adjacent pivots can mix without becoming independent

For parallel neighboring \(\mu\)-links at a longitudinal slice and aligned frozen exterior, the shared plaquette gives a real positive coupled pair kernel on \(SU(2)^2\), with quaternion density proportional to
\[
 e^{\beta(a u_0+b v_0+c\,u\cdot v)},\qquad a,b\ge a_\star>0,\quad c=1.
\]
The comparison below is for frozen aligned exterior with bounded staple multiplicities. It is not a claim that arbitrary adjacent native conditional kernels are of this form. After dividing by the maximum constant, compare \(1-u\cdot v=\frac12\|u-v\|^2\le2[(1-u_0)+(1-v_0)]\). The pair law minorizes a fixed positive fraction of the product of central Wilson laws of stiffnesses \(\beta(a+2c)\), \(\beta(b+2c)\). To see normalization uniformly, drop the nonnegative pair energy in the upper partition bound. At scale \(s\asymp\beta\) the single-link Haar integral of \(e^{-s(1-u_0)}\) is bounded above and below by constants times \((1+s)^{-3/2}\), by polar cap integration. Thus the ratio comparing the two product normalizers is bounded below by a constant independent of \(\beta\). Blocks at distinct longitudinal slices are independent in the pure pair scheme when they do not share plaquettes; an additional bounded positive-sea log oscillation preserves a one-block minorization.

This supplies product-group mixing for the extracted central pieces. But the actual tangent Hessian in scaled real adjoint coordinates has block precision \(\begin{pmatrix}a+c&-c\\-c&b+c\end{pmatrix}\) per color. Its off-diagonal covariance is \(c/[ab+c(a+b)]\), not zero. A coherent prefix insertion straddling this pair can depend on that \(O(1)\) scaled contact (\(O(\beta^{-1})\) unscaled). A bounded smooth Pfaffian tilt on a fixed positive-sea chart does not remove that leading contact. Thus central minorization cannot be used to replace actual correlated shell moments by independent reference ones.

For a signed measure \(d\nu=p\,d\mu\) let \(q=\int p_-\,d\mu/\int |p|\,d\mu\). If \(q<1/2\), for \(|F|\le1\) the difference between the signed normalized average and the \(|p|\) average is exactly \(2q/(1-2q)\) times the difference between the unsigned average and the negative-part normalized average, hence bounded by \(4q/(1-2q)\); equivalently \(2q/(1-2q)\) controls the prefactor multiplying the two-average difference. For physical current weights one needs a bound on the corresponding **marked** negative part, not just the sign minority in the uninserted law.

A scalar fixture exhibits the normalization danger: \(p(g)=\Delta+\varepsilon\chi_1(g)\) under Haar has vacuum \(\Delta\), and the coherent prefix multiplier \(\chi_1\) generates a total contact \(\varepsilon\) that persists through every later normalized suffix. The readout \(\varepsilon/\Delta\) cannot be controlled by an absolute perturbation uniform near \(\Delta=0\). This is a center-even toy real skew Pfaffian of size two, not an identified native Wilson sign sector. It specifies the need to control absolute unnormalized marked error relative to the *actual* vacuum times propagated current, or to keep the contact exactly.

## Exact signed conditional quadrature of one aligned coupled pair

Write \(u=(u_0,r_u n), v=(v_0,r_v m)\), \(z=n\cdot m\). For common-conjugation-invariant scalar readers, first average the complete raw Pfaffian and the complete raw marked polynomial under the common rotation, not a ratio or absolute value. If the resulting angular degree in \(z\) is \(D\) (recount the prefix source factors), \(\lceil(D+1)/2\rceil\)-node Gaussian quadrature against \(e^{\beta c r_u r_v z}\,dz\) on \([-1,1]\) is exact in both readers for each \(u_0,v_0\). The remaining non-product positive radial density is proportional to
\[
 \sqrt{1-u_0^2}\sqrt{1-v_0^2}\,e^{\beta(a u_0+bv_0+c u_0v_0)}
 \frac{\sinh(\beta c r_u r_v)}{\beta c r_u r_v},
\]
with the analytic value 1 at zero argument. Thus the correlated angle can be eliminated without assuming a positive Pfaffian or factorizing it; the raw signed radial numerator and vacuum still have to be enclosed, and their ratio is sensitive to the actual vacuum. This reduction does not cover an arbitrary exterior or extend to a dense connected stack without recounting its joint angular couplings.
