# Scalar projection of the October stress and its conserved contact prescription

In the selected October $SU(2)$ phase let $\rho$ be the mass-squared measure of the connected stress trace $\Theta$, with shell measure $d^3\mathbf p/(2p^0)$ at $p^0=\sqrt{u+|\mathbf p|^2}$. At Euclidean distance $r>0$ define the potential directly from the measured trace by
$$
 G(r)=\int_{(0,\infty)}\frac{d\rho(u)}{u^2}
          \int_{\mathbb R^3}\frac{e^{-rp^0}}{2p^0}\,d^3\mathbf p,
 \qquad
 \lim_{r\downarrow0} r^4\log^2(1/r)G(r)=\frac{3}{64\pi^4}.
 \tag{1}
$$
In particular $G$ is locally integrable in four dimensions. With $g_{ab}$ the Euclidean metric and $\Delta=g^{ab}\partial_a\partial_b$, the connected trace correlator and mixed stress–trace correlator have the following extensions through coincidence:
$$
 \Delta^2G,\qquad
 \frac{1}{3}(g_{ab}\Delta-\partial_a\partial_b)\Delta G.             \tag{2}
$$
The trace subtraction is the published twice-subtracted spectral prescription at zero momentum. Conservation and the chosen scalar trace uniquely fix its rotation-covariant mixed extension. The part of the connected stress two-point function obtained by Hilbert-space projection onto the trace states has extension
$$
 \frac{1}{9}(g_{ab}\Delta-\partial_a\partial_b)
             (g_{cd}\Delta-\partial_c\partial_d)G .                  \tag{3}
$$
All three expressions are derivatives of the same locally integrable function.

**Spectral weight of the potential.** The [infrared estimate](trace_infrared_spectral_weight.md) gives $\rho(\{0\})=0$ and $\int_{(0,1]}u^{-2}d\rho<\infty$. The [ultraviolet law](trace_invariant_mass_and_subtractions.md) gives $A(U)\log^2 U/U^3\to4c/3$ for $A(U)=\rho((0,U])$ and $c=3/(512\pi^5)$. Integrating by parts at $U$, with $u^{-2}A(u)\to0$ at zero, gives
$$
 B(U)=\int_{(0,U]}u^{-2}d\rho(u)
     =U^{-2}A(U)+2\int_0^U u^{-3}A(u)\,du,
 \qquad \frac{\log^2 U}{U}B(U)\longrightarrow4c.
$$
Indeed the integrand at infinity multiplied by $\log^2 u$ tends to $4c/3$, and the integral of $1/\log^2 u$ from $2$ to $U$, divided by $U/\log^2 U$, tends to one. Thus $M^{-2}\log^2 M\,dB(M^2u)$ tends weakly on bounded mass windows to $c\,du$, including the zero endpoint. The shell rescales by $M^2$ on momenta $p=Mq$. Its integral against any continuous compactly supported four-momentum test is continuous down to zero mass by the locally integrable spatial majorant $1/(2|\mathbf q|)$. Hence the rescaled four-momentum measure of $G$, with factor $M^{-4}\log^2M$, tends to $c$ times Lebesgue measure on the future cone. Polynomially weighted positive-time Laplace tests also converge: the rescaled mass up to scaled mass squared $U\ge1$ is at most $C U$ uniformly for large $M$ by the displayed asymptotic. Together with the spatial shell bound this gives a polynomial bound for the mass of momentum balls, uniform also after any fixed polynomial multiplier. The exponential controls their tails. Since $\int_{p^0\ge|\mathbf p|}e^{-p^0}d^4p=8\pi$, this proves (1). The same shell formula gives $G(r)\to0$ at infinity by dominated convergence for $r\ge1$.

**Subtractions and uniqueness.** In the Fourier convention $\widehat G(k)=\int e^{-ik\cdot x}G(x)\,d^4x$, let $s=g^{ab}k_a k_b$. Then as a tempered distribution
$$
 \widehat G(k)=(2\pi)^3\int_{(0,\infty)}\frac{d\rho(u)}{u^2(s+u)}.
$$
For the shell transform one can first restrict $u$ to compact positive intervals and use the positive radial Euclidean shell kernel. In position space the increasing cutoffs converge as distributions by (1), positivity and boundedness for $r\ge1$. In momentum space the infrared part is bounded by $C/s$, locally integrable in four dimensions, and the ultraviolet part by $\int_1^\infty u^{-3}d\rho<\infty$. Thus the limit has precisely the displayed Fourier transform. Multiplying by $s^2$ gives the twice-subtracted scalar at zero. The mixed transform for $s>0$ is $(g_{ab}-k_a k_b/s)s^2\widehat G/3$. The differential forms in (2) give its conservation and trace distributionally, including the origin. On each massive shell off coincidence $\Delta$ acts by $u$ and the continued mixed stress is $(g_{ab}-\partial_a\partial_b/u)/3$ times the trace shell, by the [actual conserved stress and continuation](trace_stress_all_distances.md).

Any other rotation-covariant conserved extension of this separated mixed tensor with this same scalar trace differs by a distribution supported at $x=0$. Its Fourier transform is a polynomial tensor; at every $k\ne0$ it has only the metric and $k_a k_b$ components by the rotations preserving $k$. Transversality and zero trace force both components to vanish. A polynomial zero on this open set is identically zero. This establishes uniqueness for the mixed extension once the scalar prescription is fixed.

**Positive projection and measured lower bounds.** The Hilbert subspace spanned by smeared trace vacuum vectors identifies with $L^2(\mu)$, where $\mu$ is the positive forward-cone measure of $\Theta$. Indeed their inner products are the $L^2(\mu)$ pairings of their Fourier tests, and these tests are dense. For the centered Minkowski stress $M_{ab}$ the mixed measure has density $h_{ab}=(\eta_{ab}-p_ap_b/u)/3$ with respect to $\mu$, with $\eta_{ab}$ of signature $(+---)$. Thus projection of a stress vector with test $f$ is represented by $h_{ab}\widehat f$ in the trace space, with its integrability following from positivity of the original two-point matrix. The projected covariance is $h_{ab}h_{cd}\,d\mu$, with positive semidefinite remainder. Continuing the two factors as in (2) gives (3) at separated points. Its trace in either pair recovers the mixed extension in (2). This argument defines a projection of vacuum states and requires no extra local field.

On the time axis, the projected temporal-stress diagonal has shell numerator $|\mathbf p|^4/9$ against $u^{-2}d\mu$, and a spatial off-diagonal shear in two distinct directions has $p_1^2p_2^2/9$. The angular average of $p_1^2p_2^2$ is $|\mathbf p|^4/15$. Therefore the corresponding separated projected covariances, multiplied by $r^8\log^2(1/r)$, have limits
$$
 \frac{4\pi c}{9}\int_0^\infty e^{-E}\frac{E^7}{7}\,dE
       =\frac{15}{8\pi^4},\qquad
 \frac{1}{15}\frac{15}{8\pi^4}=\frac{1}{8\pi^4}.
$$
The full temporal-stress and shear diagonal correlations on that axis have lower limits at least these numbers with the same rescaling: the residual diagonal spectral measure is positive and the positive-time Laplace kernel is positive. Both continued diagonal products carry positive sign. These constants quantify the contribution compelled by the trace; the independent traceless stress spectrum can add to both correlations.
