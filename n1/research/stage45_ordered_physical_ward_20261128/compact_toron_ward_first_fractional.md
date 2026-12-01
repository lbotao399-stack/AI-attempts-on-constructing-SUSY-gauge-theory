# The first fractional toron correction to the compact thermal Ward ratio

Use the original compact Wilson–Majorana model, full probe \(\chi(0)\), the prescribed two spin traces, and \(t_{\rm s}=N/3\). Write \(\lambda=4/g^2\), \(t=2N^4\lambda\), \(h=N^{-1}\). At each fixed compatible \(N\ge12\), the actual compact source integral admits an expansion through its first possible fractional order \(t^{-1/2}\) relative to its common flat Laplace power. After the common logarithm, this is a \(g/\log t\) term. This note separates it from all terms rational in \(\log t\) coming from its leading source and vacuum coefficients.

On the narrow ordered-root interval \(|m|\le M/N^4\), the coefficient of \(g/\log t\) in the **unscaled** compact Ward ratio is at most
\[
 C_M N^{-4}(1+\log N).
 \tag{1}
\]
The direct mixed toron–normal terms cannot contribute to this first fractional order. The harmonic scalar channels at bare \(m=0\) cancel at that order by an exact Wilson spin identity. The remaining scalar coefficient comes from a second derivative in flat toron angles of the ordinary normal response. The remainders in the small-\(g\) expansion are fixed-period estimates. Equation (1) does not compare to the interacting shifted bare mass window \(m\simeq-\alpha_* g^2\) at logarithmic running coupling.

## Which actual compact terms contribute at fractional order

Use the gauge-invariant tree-gauge description and the local central Coulomb coordinates \((p,v)\) of [the compact logarithmic source calculation][log]. Choose the logarithmic slice in the form \(u_{x,\mu}=\alpha_\mu(p)+v_{x,\mu}\) with \(\alpha_\mu(p)=2\arcsin(|p_\mu|)p_\mu/|p_\mu|\). Thus \(p\) is the constant quaternion vector, and the real mean-zero \(v\) is the nonconstant transverse link coordinate. This chart has the same exact constant-link toron action and preserves each coordinate reflection as a signed permutation of link logarithms. In particular the scalar vacuum and normal determinant Hessians have no mixed coordinate Hessian entries at the center. We have
\[
 S(p,0)=2N^4Q(p),\qquad Q(p)=\sum_{\mu<\nu}|p_\mu\times p_\nu|^2 .
\]
At fixed \(p\), \(v=0\) is stationary and its Hessian has a common positive gap in a small fixed-period chart. Let \(J_0(p)\) be the exact leading Haar and normal Gaussian factor. The normal Gaussian at fixed \(p\) is translation invariant and supported on mean-zero link fields. It follows that the expectation of every linear normal curvature \(L_p(v)\) is zero under any translation-invariant scalar weighting on this subspace. The central Coulomb density is translation invariant in these coordinates, as seen directly from its slice Faddeev determinant and product Haar factors. This includes the order-\(g\) normal action, Haar and vacuum corrections. This is a mean-zero statement within the conditional fluctuation integral.

Let \(p_O(p,v,m)\) be the actual source Berezin polynomial, including its two original clovers, before the gauge integration and without dividing by a background Pfaffian. Its central expansion can be checked using the inverse in the small central neighborhood, where the free AP propagator is invertible, and continued in the original polynomial. Write \(F_{\rm T}(p)=F(p,0)\). Its leading plane is \(4(p_\mu\times p_\nu)\) in principal quaternion coordinates. Write \(F(p,gv)=F_{\rm T}(p)+g L_p(v)+g^2 Q_p(v,v)+\cdots\) using the actual four-clover words. Uniform fixed-period normal integration, including its full local density, gives for the source after its factor \(g^{-2}\) is applied
\[
 \lambda^{-n/2} e^{-tQ(p)}
 \left[g^{-2}J_0(p)p_O(p,0,m)+a_2(p,m)+O_N(g^2)\right],
 \qquad n=9(N^4-1).
 \tag{2}
\]
The error is uniform in the fixed small chart and small real mass interval. Ordinary stationary integration gives this with smooth \(a_2\). To see its even powers directly, after \(v\mapsto gv\) the simultaneous changes \(g\mapsto-g,\ v\mapsto-v\) preserve the Taylor integrand and a symmetric local normal cutoff. The outside normal tube is Gaussian-small. When the prefactor \(g^{-2}\) is used, expand the smooth normal integral two orders further. Terms in the normal scalar correction multiplying \(p_O(p,0,m)\) are \(O_N(|p|^4)\) in \(a_2\).

In particular, to determine the homogeneous degree-two coefficient of \(a_2\), it is necessary to check the following actual mixed terms.

- \(F_{\rm T}L_p/g\) times a first odd normal action, Haar or vacuum factor has zero expectation by translation and the mean-zero constraint, as above. With the first *open* fermion inverse correction, the degree-two coefficient uses the \(p=0\) gauge covariance and \(p=0\) fermion line. The gauge covariance is color diagonal and the latter is color diagonal before the link insertion. After the contraction the color matrix is \(J_b{}^{ab}\) or \(J_b{}^{ba}\), with \(J_b\) cross product by the color basis vector \(b\). Both entries are zero for every \(a,b\). This uses both source orders and the literal color of the Wilson link vertex.
- \(F_{\rm T}Q_p\) can have degree two only through \(\mathbb E Q_0(v,v)\), an adjoint vector invariant under all color rotations. It is zero in each plane.
- Terms carrying both \(F_{\rm T}\) factors in \(a_2\) have degree at least four. All degree-three terms integrate to zero against the even angular quartic weight. In particular the preceding cancellations do not require a declaration that the entire mixed source is an odd function.

Thus the angular homogeneous degree-two part of \(a_2\) comes solely from the ordinary \(L_pL_p\) normal two-point response, including its \(J_0(p)\) and flat Pfaffian factor. The full degree-six harmonic term, if present, comes from \(p_O(p,0,m)/g^2\) in (2). These are statements about the actual compact polynomials, rather than a Wick prescription that discards mixed diagrams.

The central radial power count through the first fractional order is exact. The angular weight \(e^{-\tau Q(\omega)}\) on \(S^{11}\) is even and invariant under \(SO(3)\times O(4)\). Its ordinary angular integral is \(\mathfrak l\tau^{-3}+O(\tau^{-4})\). A smooth angular insertion vanishing quadratically in the normal directions to the rank-one angular locus has leading order \(O(\tau^{-4})\) with next order \(O(\tau^{-5})\), by its ordinary normal Taylor expansion in six real normal coordinates. Each harmonic coefficient of \(p_O(p,0,m)\) has this vanishing because both constant clovers are analytic multiples of the plane cross products. Applying \(\tau=t r^4\) gives:
\[
\begin{array}{c|cc}
 \text{term}&\text{radial factor}&\text{orders through }t^{-7/2}\\ \hline
 a_2^{[0]}&r^{11}dr&t^{-3}\log t,\ t^{-3}\\
 a_2^{[2]}&r^{13}dr&t^{-3},\ t^{-7/2}\\
 g^{-2}p_O^{[4]}&t\,r^{15}dr&t^{-3}\log t,\ t^{-3}\\
 g^{-2}p_O^{[6]}&t\,r^{17}dr&t^{-3},\ t^{-7/2}
\end{array}
\tag{3}
\]
Square brackets denote homogeneous degrees in \(p\). The remainders \(a_2^{[\ge4]}\) and \(g^{-2}p_O^{[\ge8]}\) have a leading finite \(t^{-3}\) term and an \(O_N(t^{-4}\log t)\) remainder. For the latter claim the angular jets of the residual are \(O(r^8Q(\omega))\) in value, with quadratic normal vanishing; this follows by factoring out the two cross products before Taylor expansion. The angular estimates then give an error \(t^{-4}\int_{t^{-1/4}}^\delta dr/r\). The inner ball is \(O(t^{-4})\). The ordinary residual is identical with \(r^4,\tau^{-4}\) in place of \(r^8,\tau^{-5}\). The noncentral flat region has an ordinary Morse–Bott expansion in integer powers of \(\lambda^{-1}\) and has no \(t^{-7/2}\) term relative to this radial convention.

Thus the unnormalized canonical channels, after their common normal power is removed, have an actual expansion
\[
 A c_{O,N}^0\log t+B_O+t^{-1/2}D_O+O_N(t^{-1}\log t).
 \tag{4}
\]
Here \(A>0\) is the leading vacuum coefficient, \(c_{O,N}^0\) is the exact ordered canonical channel, and \(D_O\) comes from precisely the two rows of (3) that have the fractional power. The coefficients \(B_O\) include the noncentral finite parts and central constants. The vacuum has the corresponding expansion. The estimate (4) holds for each fixed \(N\) and uniformly on a fixed-period small mass interval. All asymptotic powers here refer to the limit \(g\downarrow0\) at that period.

## Exact harmonic scalar cancellation at bare mass zero

This tests genuine harmonic terms of the original Wilson matrix, rather than a continuum replacement. In the constant background, use a small physical toron angle \(\varepsilon X_\mu\), so its link is \(\exp(i h\varepsilon X_\mu\cdot\sigma/2)\). The two constant clovers force spatial momentum zero on the fermion line after the spatial sink sum. Put \(u=h r\), where \(r=(2n+1)\pi\) is an antiperiodic temporal momentum in physical units. The inverse of the physically scaled free Wilson operator at \(m=0\) is exactly
\[
 G_0(r)=a+b\gamma_0,\qquad
 a=h/2,\quad b=-i(h/2)\cot(u/2).
 \tag{5}
\]
Its scalar part is a time contact, so it gives zero at every separated time, including the two central-difference shifts. Let \(J_\mu=J(X_\mu)\) with \(J(X)Y=X\times Y\) and a consistent adjoint sign. The first and second variations of the physically scaled Wilson operator in \(\varepsilon\) are
\[
 V_1^i=\gamma_iJ_i,\quad V_2^i=-aJ_i^2,\qquad
 V_1^0=(\gamma_0\cos u-i\sin u)J_0,\quad
 V_2^0=a(-\cos u+i\gamma_0\sin u)J_0^2 .
\]
These follow by expanding each exact transport and inverse transport. At the harmonic degree-six order the relevant spin-colored inverse is the even-spin part of \(G_0V_1G_0V_1G_0-G_0V_2G_0\). It has the following components.

- The diagonal temporal scalar part is zero: with a temporal angle only, each color inverse has scalar \(h/2\) independently of its shifted frequency.
- Each diagonal spatial scalar part is \(2a^3J_i^2\). Indeed \(G_0\gamma_iG_0=(a^2-b^2)\gamma_i\); adding the quadratic Wilson vertex gives scalar \(a(a^2-b^2)+a(a^2+b^2)=2a^3\). This is time contact and has no separated contribution.
- For distinct indices the even spin parts are antisymmetric. Combining the two orders \(\mu,\nu\) gives
\[
 a(a^2-b^2)\sum_{\mu<\nu}\sigma_{\mu\nu}
       \Gamma_{\mu\nu}J(F_{\mu\nu}(X)),\qquad
 \sigma_{0i}=-1,\quad \sigma_{ij}=1 .
 \tag{6}
\]
For an electric pair the coefficient uses \(a\cos u-i b\sin u=-a\) exactly. For a magnetic pair it is \(a\). The color commutator is \(J(X_\mu\times X_\nu)\).

The full constant clover is even under reversal of all \(X_\mu\): at a constant field this operation permutes the four oriented plaquette leaves. Thus its higher-order correction at harmonic degree six multiplies the free scalar contact and gives no separated scalar trace. The quadratic variation of the common Haar or vacuum factor likewise multiplies that contact. The only remaining scalar traces at that degree therefore come from (6).

For nonzero spin trace of \(\Gamma_A\Gamma_C\Gamma_B\), the three planes must form a coordinate triangle. For distinct \(i,j,k\), the color triple product of the three plane cross products is \(\det(X_i,X_j,X_k)^2\), up to its permutation sign. The spin trace is \(4\) times the same sign since \(\Gamma_{ij}\Gamma_{ik}\Gamma_{jk}=I\) in increasing index order. Consequently their product is \(4\det(X_i,X_j,X_k)^2\) for every corresponding permutation. The middle plane carries \(\sigma_C\) in (6). In the full \(\chi\)-sink trace the spatial triangle contributes \(+24\) times this common angular moment. Each of the three triangles containing the time index contributes \(-8\) times that moment, since two of its planes are electric and one magnetic. Their angular weights agree by the \(O(4)\) invariant \(e^{-\tau Q}\). They cancel for every \(\tau\). With the electric sink and the full probe, for each choice of its electric plane in a time triangle, the two middle-plane choices have signs \(-1,+1\) and cancel within that triangle. Thus both full scalar \(c_1\) and electric scalar \(e_1\) harmonic degree-six angular coefficients are exactly zero at \(m=0\) for the prescribed separated times and any finite period.

For \(|m|\le M h^4\), write \(z=Nm\). The physical mass derivative of the time-only inverse at zero background is bounded by \(C_M/|r|^2\); the inverse itself is \(C_M/|r|\) on the AP modes represented in the centered Brillouin zone. The \(V_1\) are uniformly bounded and \(V_2=O(h)\). The second inverse coefficient and its \(z\)-derivative, with one scaled central difference, are summable in \(r\) with uniform constants by these bounds. The pure free term is treated by its exact one-dimensional Wilson pole. Thus the harmonic scalar degree-six physical-angle coefficient and its scaled time difference are \(O_M(|z|)=O_M(h^3)\) on the stated window, using the cancellation at zero. Its vector channels are bounded. It is the actual all-angle degree-six coefficient that is bounded before taking its radial finite part, so the same estimates hold for the latter.

## The ordinary normal Hessian and the projected coefficient

The angular average of any homogeneous degree-two term under \(e^{-\tau Q}\) is its Euclidean trace divided by \(12\) times \(\mathfrak a(\tau)\), with \(\mathfrak a\) from [the radial calculation][radial]. It suffices to calculate this trace along the twelve axes in \(p\). Each of those constant link variations is a flat Cartan field. For the ordinary \(L_p L_p\) covariance the logarithmic mean-zero normal complement can be replaced along such an axis by the covariant transverse complement with the complete unshifted four-momentum zero excluded in each color. The linear clover annihilates a covariant gradient, and the normalized Hessian Gaussian changes by a constant linear Jacobian, so the curvature contraction is the same. The result is the exact ordinary twisted flat mode sum with that one mode omitted, not the full noncentral flat covariance. The relevant physical angle along the axis is \(\theta=2N\arcsin(p)\).

The canonical scalar response and its scaled central time difference along each of these flat axes have \(C^2_\theta\) bounds \(O_M(h^3)\) in a fixed small angle interval when \(|z|\le M h^3\). Here are the needed mode estimates.
For a spatial mode \(k=x/N\) the scalar Wilson numerator of the temporal pole is
\[
 A_f=\frac{2m+\sum_i(1-\cos k_i)^2+(m+W_s)^2}{2(1+m+W_s)} .
\]
Its mixed-time contribution is bounded by \(C_M(|z|+h^3(1+|x|)^4)\) times the exponentially weighted time kernel, with the same canonical bounds after a time difference and up to two small-axis derivatives. The temporal twist near the origin is always uniformly AP for the fermion. Nonzero integer spatial modes have a uniform scaled gauge gap and exponential bounds, including the two derivatives, by the time-product formulas of [the flat calculation][flat]. For the remaining spatial zero integer mode, the axis cases are elementary. A purely temporal twist has zero shifted spatial momentum. Its separated electric covariance comes only from subtracting the absent zero temporal integer mode from the contact polynomial, so the scaled covariance and its derivatives are bounded. A purely spatial axis twist has untwisted time. Write \(y=NE_g\). In units scaled by \(N^{-1}\), the removed-zero gauge scalar kernel is represented by
\[
 \frac1{y^2}\left[
 \frac{E_g}{\sinh E_g}\frac{y/2}{\sinh(y/2)}
       \cosh\!\bigl(y(1/2-s)\bigr)
 -\left(\frac{E_g/2}{\sinh(E_g/2)}\right)^2
 \right].
\]
The bracket is even analytic and zero at \(y=0\), so this expression and its required derivatives are uniformly bounded. The original clover polynomials are obtained by the same temporal differences and spatial multipliers as at zero twist; their contact terms are tracked before the omitted mode is subtracted. This proves the stated scalar small-axis bounds. Vector responses and their same derivatives are \(O_M(1)\).

The quadratic scalar prefactor from the flat \(J_0(p)p_m(p,0)\) changes these bounds by at most \(1+\log N\) after it is divided by its value at the center and differentiated in the physical angle. This follows from the flat charged determinant shift with all constant modes excluded. Its zero-angle Hessian is \(N^{-2}\sum_{q\ne0}\partial_q^2\log\widehat q^{\,2}\) up to fixed constants and a finite-dimensional link Jacobian. Its absolute size is \(O(1+\log N)\) by the [pure-gauge midpoint calculation][gauge]. The AP Pfaffian has the same bound from its \(\sum_q\partial_q^2\log\Delta_m\), by the [fermion sea calculation][sea]. Their linear derivatives vanish by color. These estimates prove that the normalized degree-two radial normal scalar coefficient is \(O_M(h^3(1+\log N))\) in physical angles, and the corresponding vector coefficient is \(O_M(1+\log N)\).

Convert the two angle derivatives to quaternion \(p\) derivatives at zero, costing \(O(N^2)\). For the harmonic normalization, \(N^4g^{-2}(4p_\mu\times p_\nu)^2\) has common radial prefactor \(2t r^4\), so it contains no extra volume power beyond (3). Its degree-six response has the additional \(O(N^2)r^2\) from the physical-angle inverse derivatives, or a bounded \(O(r^2)\) clover or coordinate correction. The latter multiplies the scalar time contact at \(m=0\). The radial \(t^{-1/2}=g/(\sqrt8\,N^2)\) cancels these two powers of \(N\). The resulting coefficient of \(g/\log t\) in the canonical \(c_1,e_1\) and their scaled time differences is \(O_M(h^3(1+\log N))\); in the vector channels it is \(O_M(1+\log N)\). These statements use ratios to the common leading constant \(A\) in (4). Angular constants are finite integrals on the fixed twelve-dimensional toron sphere and are independent of \(N\). In the harmonic degree-six case its coefficient is the radial finite integral after subtracting the leading \(\tau^{-4}\) angular term, which has precisely these fixed-dimension bounds. The exact scalar harmonic cancellation above sets this integral to zero at \(m=0\).

Finally form the physical quotient from the entire canonical channel vector. Common scalar normalization cancels, so (4) permits subtracting the complete rational expression obtained by applying that quotient to \(c^0+B/(A\log t)\), with all original channels in \(c^0,B\). The coefficient of \(g/\log t\) is its differential at \(c^0\) applied to \(D/(A\sqrt8\,N^2)\). At the ordered value the denominator has a fixed positive canonical margin, the vector channels are bounded and the scalar channels \(c_1,e_1\) and their scaled time differences are \(O_M(h^3)\), by [the ordered root calculation][ordered]. The original numerator contains one such scalar channel in each product because \(\tau_2=\partial^c e_1\) and \(s_2=\partial^c(c_1-2e_1)\). Every derivative of the numerator therefore either evaluates a fractional scalar correction of order \(h^3(1+\log N)\), or multiplies a fractional vector correction by a tree scalar of order \(h^3\). The same bound holds for its denominator response after multiplication by the ordered ratio. This is the coefficient bound for \(N\mathfrak m_N\); division by \(N\) proves (1).

In particular, writing \(L=\log t\) and \( \mathscr R\) for the scaled channel quotient, this defines the coefficient by
\[
 \mathfrak m_N(m,g)
   =N^{-1}\mathscr R(c^0+B/(AL))
        +\frac{g}{L}\,\zeta_N(m)
        +O_N(g/L^2+g^2),\qquad
 \zeta_N(m)=\frac{1}{\sqrt8\,N^3}
              D\mathscr R_{c^0}[D/A].
\]
The rational expression retains the noncentral finite parts in each channel and contains all powers of \(L^{-1}\) coming from the leading logarithmic terms. Thus the quoted fractional coefficient is not an artifact of truncating that series at order \(L^{-1}\).

## The leading harmonic continuum residual is not identically zero

There is a useful independent check on what the cancellation does. In the harmonic continuum model take \(A_\mu=\varepsilon X_\mu\) and \(F_{\mu\nu}=\varepsilon^2(X_\mu\times X_\nu)\). For the AP time resolvent \(G_z(r)=a_z+b_z\gamma_0\), \(a_z=z/(r^2+z^2)\), \(b_z=-ir/(r^2+z^2)\), the residual \(\partial_s S_0+z\chi\) paired with the harmonic \(\chi\) has a nonzero order-\(\varepsilon^2\) angular coefficient. Put \(E_\nu=\sum_\mu[X_\mu,[X_\mu,X_\nu]]\) and
\(k_\tau=\frac1{12}\mathbb E_{\omega,\tau}\sum_\nu |E_\nu|^2>0\),
with the normalized sphere law \(e^{-\tau Q}\). The finite positive value follows from homogeneity, \(E=-\nabla Q/2\), away from the flat cone. Clifford Bianchi reduces the factor \(\Gamma(F)\gamma_\mu J(X_\mu)\) to \(\sum_\nu\gamma_\nu E_\nu\). Color and \(O(4)\) invariance give
\[
 \mathbb E_{\omega,\tau}\,E_\rho\cdot[X_\nu,F_{\alpha\beta}]
   =k_\tau(\delta_{\rho\beta}\delta_{\nu\alpha}
                         -\delta_{\rho\alpha}\delta_{\nu\beta}),
\]
by summing the defining contraction over \((\alpha,\beta)=(\nu,\rho)\). The spin matrix in the ordered trace is therefore
\(\sum_{\alpha<\beta}(\gamma_\beta G_z\gamma_\alpha-\gamma_\alpha G_z\gamma_\beta)G_z\Gamma_{\alpha\beta}
=6(2a_z^2-b_z^2)I-6a_z b_z\gamma_0\).
With the same ordered \(C\) trace conventions, the two residual Fourier traces at this order, apart from the common \(\varepsilon^2\) and source factors, are
\[
 -24 k_\tau\frac{r^2+2z^2}{(r^2+z^2)^2},\qquad
 -24 i k_\tau\frac{zr}{(r^2+z^2)^2}.
\]
At \(z=0\) the first trace is nonzero at separated times, while the second and the scalar denominator companion vanish. Thus the harmonic continuum defect itself is present even where its leading projected mass contribution vanishes. For bounded \(z\) near zero its projection is at most a constant times \(|z|\) in this model. It cannot by itself be used to cancel all terms in the full nonzero-mass Ward residual.

## Replay

Run `OPENBLAS_NUM_THREADS=1 python3 -I -B verify_toron_scalar_cancellation.py`. It applies the exact spin matrices and quadratic Wilson inverse coefficient for a noncommuting toron at periods 6, 9 and 12, then checks that coordinate permutation averaging leaves only a temporal contact in both scalar channels. It also verifies the continuum harmonic residual tensor against signed coordinate averaging at three scaled masses. The symmetry and uniform bounds are proved above.

[log]: fixed_period_compact_ward_log.md
[flat]: flat_holonomy_finite_part.md
[ordered]: ordered_ward_next_coefficient.md
[radial]: compact_toron_fractional_term.md
[gauge]: ward_pure_gauge_polarization.md
[sea]: ward_fermion_sea_polarization.md
