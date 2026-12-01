# A simple scalar mass root in the actual October conditional fiber

Use the exact tagged [October conditional law](october_identity_covariance.md) on the [curved retained-link domain](october_curved_covariance.md) \(\delta\le\min(\delta_0,g)\), the bare centered Wilson pin and the original thermal seam. Let \(Q\) be its normalized covariant cell average, let \(a>0\) be fixed and let
\[
 L_m=D_W(m)+aQ^\dagger Q,\qquad
 S_m=I-aQ L_m^{-1}Q^\dagger .
\]
Here \(a S_m\) is the unrescaled retained quadratic, obtained by completing the original Majorana Gaussian square with coefficient \(a\). With the same shortest coarse paths and their spin signs as in the [first-block scalar condition](b08_conditional_slope.md), set
\[
 M_x(U;m)=\frac1{12}\operatorname{Re}\operatorname{tr}\sum_y
                    (S_m)_{xy}\mathcal T^x_{V}(y,x).
\]
The gauge-invariant observable has the normalized same-sea expectation \(F_g(m)=\mathbb E_{\nu_{V,m,g}}M_x(U;m)\) when the bare mass is also \(m\) in the lifted Pfaffian of the actual October gauge law.

On the fixed compact mass interval in that theorem, with \(g\le g_0\) small enough, the following bounds hold with constants independent of the volume:
\[
 \left|F_g(m)-\frac{m}{m+a}\right|
 +\left|F_g'(m)-\frac{a}{(m+a)^2}\right|
 \le C(g^2+e^{-cN}).
\]
For \(g^2+e^{-cN}\) small enough this gives a unique simple real zero on the interval, at distance \(O(g^2+e^{-cN})\) from zero. In particular it persists on \(g^2=K/\log N\) with any fixed \(K>0\).

## Proof

The full pinned inverse has the uniform compact gap of the October theorem. Expand it locally using the convergent operator series on a small common complex link-and-mass neighborhood. The exponential atom bounds for \(S_m\) and for the mass marks \(h_z=\frac12\operatorname{Re}\operatorname{tr}(L_m^{-1})_{zz}\) depend only on finite path lengths, the operator gap and the fixed coefficients. In particular the localization proof of [(3) and (4)](b08_conditional_slope.md) applies to the centered pin, with the factor \(a\) in \(S_m\). In a local ordered gauge about the observable's anchor, the staircase and coarse transport angles cost a weighted \(O(\delta)\); tails reaching the chart seam are exponentially small. Each traced atom and its explicit mass derivative have zero first color variation at simultaneous identity by color conjugation. The local Taylor estimate is quadratic in the staircase angles and the relative fine angles. The simultaneous marginal estimate of the curved October theorem gives \(O(g^2)\) relative fine-angle second moments, so with \(\delta\le g\) the two mean probe errors are bounded by \(C(g^2+e^{-cN})\).

For the reference value use periodic free spinors first. The normalized \(3^4\)-site mean sends a fine constant to nine times that constant on the coarse lattice, and \(Q^\dagger Q\) is the identity on fine constants. Thus \(L_m\) acts on them by \(m+a\). Summing the complete coarse row of \(S_m\) gives \(m/(m+a)\). Moving the thermal seam to a distant plane from the anchor leaves all short atoms unchanged, so the original thermal reference, with its transported paths, differs by \(O(e^{-cN})\), also after the explicit derivative.

For the derivative of the probability density, use the exact full compact quotient before the real coordinate change. The gauge factors and the tag law are mass-independent, and \(\partial_m\log f=\sum_z h_z\). In the whitened, tagged representation of the October theorem, the swap-graph connectivity decays exponentially. For the scalar marks this gives the same Hölder estimate as in [(5) and (6)](b08_conditional_slope.md). The observables are independent of the tags at fixed fine coordinates. Changes under a cell swap thus depend only on the continuous coordinates, with the same local derivative bound from vanishing first color variation. Here \(u=gT\phi\) has no stationary displacement. The local derivative gains a factor \(O(\delta+g+e^{-cN})\) in eighth moment by the color-singlet estimate. The resulting local covariance bound is \(C g^2(\delta+g+e^{-cN})^2 e^{-c d(x,z)}\). Its sum is \(O(g^4)\) up to exponentially small winding terms, independently of volume. Combining it with the mean explicit mass derivative proves the derivative estimate above. The reference derivative is bounded strictly below by a positive constant on the fixed mass interval. The small error gives strict monotonicity, and opposite endpoint signs at \(m=\pm C'(g^2+e^{-cN})\) give existence and the stated root bound.

This result uses all fine gauge fields, all tag branches and the actual bare lifted body in the stated retained domain. It applies to a projected mass in a single conditional blocking law. The subsequent integration over nonconstant coarse fields and matching to the physical supersymmetric Ward condition remain open.
