# The order-two massive Majorana pressure from local hopping traces

OpenAI Codex, independent Wilson-route reviewer. Fix $m>0$ in the original four-dimensional thermal Wilson–Majorana theory, $g^2=K/\log N$, $V=N^4$, and let $P_m$ be its oriented positive Pfaffian. Along the positive interpolation with gauge density proportional to $P_m^t e^{-S_g}$, $0\le t\le1$, the local hopping expansion independently gives the finite coefficient of
$$
 \frac{1}{g^2 V}\log\frac{Z_m}{Z_{\rm g}P_m(I)}.
$$

**Uniform massive expansion.** Put $h=1/(4+m)$ and $D_W=(4+m)(I-h H)$. Each directional summand of $H$ is $P_\mu^- T_\mu+P_\mu^+T_\mu^*$ with $P_\mu^\pm=(I\pm\gamma_\mu)/2$. It is unitary since the orthogonal spin projectors commute with the unitary covariant shift. Thus $\|H\|\le4$ for every gauge field, including unitary thermal signs. The exact log of the positive oriented Pfaffian is
$$
 \log P_m=6V\log(4+m)-\tfrac12\sum_{n\ge1\;\mathrm{hopping\ powers}}
             \frac{h^n}{n}\operatorname{Tr} H^n ,
$$
up to a field-independent orientation constant that cancels. Indeed $4h<1$ gives the convergent log-determinant power series, continuously fixed from $h=0$.

The mean plaquette defect under every interpolation $t$ is $O_m(1/\beta)$ by the one-half stiffness comparison: both $P_m$ and $P_m^t$ obey positive $e^{\pm C_m V}$ bounds, also with fixed compact anisotropic plaquette stiffnesses. The intensive mean of each local trace $H^n$ tends at fixed $n$ to its flat value by a finite tree filling. Uniform convergence of the unscaled series therefore gives $V^{-1}\mathbb E_t\log P_m -V^{-1}\log P_m(I)\to0$ for every sequence of $t\in[0,1]$, also at anisotropic stiffness. Integrating in $t$ gives the corresponding pressure. Relative entropy of the interpolated measure against the pure law divided by $V$ tends to zero because its two terms have the same limit. The [full spacetime pure Maxwell pressure and entropy comparison](full_absolute_curvature_law.md) therefore gives the joint weak lattice Maxwell law of every fixed finite tree-transported curvature patch. Secants in positive orientation-specific stiffnesses give $\beta\mathbb E_t(1-q_P)\to3/4$ at isotropy as in the [pure mean calculation](physical_plaquette_coefficient.md); positivity allows the same log-pressure convexity for any plane. The limit in distribution of $\beta(1-q_P)$ has mean $3/4$, so these variables are uniformly integrable. All claims hold for any convergent sequence of $t$ and hence uniformly in $t$.

Fix $n<N/4$ and a site $x$. Its diagonal $H^n(x,x)$ sees a box of radius $n$ on which the spin seam can be trivialized. Rotate the box links to a coordinate tree frame. Every marked relative link is a product of at most $C(1+n)^2$ conjugated elementary plaquettes. Its squared logarithm norm has expectation at most $C_m(1+n)^4/\beta$ by the chord inequality, the compact principal-angle bound and Cauchy–Schwarz. In the adjoint the fundamental logarithm may equivalently be used before applying the adjoint map. Summing over at most $C(1+n)^4$ links bounds the mean squared maximum of these angles by $C_m(1+n)^8/\beta$. Extend the framed field by identity off the box and interpolate its links by their one-parameter subgroups from identity. This agrees with the required local trace at its endpoint. Along this interpolation $\|H\|\le4$, and its first and second derivatives have norms bounded by four times the maximum adjoint angle and its square, respectively. Indeed the two spin-projected shifts in one direction again have orthogonal domains and ranges. At flat background the first derivative of the local spin-color trace is exactly zero by tracelessness of each infinitesimal color rotation. Two product differentiations and Taylor's theorem yield
$$
 g^{-2}\mathbb E_t\big|\operatorname{tr}_{12}
          [H^n(x,x)-H(I)^n(x,x)]\big|
     \le C_m (1+n)^{10}4^n .
$$
For $n\ge N/4$ the trivial trace bound $24\,4^n$ gives an exponentially small total tail even after division by $g^2$. Thus all fixed-power coefficients may be summed after taking the rescaled limit, uniformly in $t$. At fixed $n$ the rooted adjoint link logarithms divided by $g$ have the local tree-gauge Gaussian vector potential as weak limit, since the product of a fixed number of near-identity plaquettes linearizes in probability. Their squared norms are uniformly integrable by the same finite plaquette filling and the preceding energy result. The second Taylor remainder divided by $g^2$ consequently tends to zero in mean after subtracting its quadratic term, by continuity of the fixed-polynomial Hessian and uniform integrability. The scalar coefficient is the expectation of the flat Hessian divided by two on the Gaussian. A finite local trace is gauge invariant with zero first variation. Its Hessian kills pure gauge directions, by differentiating this invariance; the nonlinear change of chart is multiplied only by the zero first derivative. Thus one may equivalently evaluate with the translation-invariant Gaussian potential of covariance $\delta_{\mu\nu}/\hat k^2$, $\hat k^2=4\sum_{\nu\;\mathrm{axes}}\sin^2(k_\nu/2)$, at midpoint Fourier phases. Its curl has precisely the Maxwell law of the tree calculation. Averaging at $x$ and integrating $t$ gives the assertion for the log pressure.

**Spin trace and sign.** In the fundamental normalization $-i\sigma_j/2$ the three adjoint generators obey $\operatorname{tr}_{\rm ad}(T_j T_k)=-2\delta_{jk}$. With $p$ the incoming fermion momentum and $k$ the external midpoint momentum, the one-link derivative in direction $\mu$ is $V_\mu(p,k)T_j$, with
$$
 V_\mu(p,k)=-P_\mu^-e^{i(p_\mu+k_\mu/2)}
                 +P_\mu^+e^{-i(p_\mu+k_\mu/2)} .
$$
This is $\gamma_\mu\cos(p_\mu+k_\mu/2)-i\sin(p_\mu+k_\mu/2)$ and also equals the return vertex $V_\mu(p+k,-k)$. Two derivatives at a link give $-(P_\mu^-e^{ip_\mu}+P_\mu^+e^{-ip_\mu})T_j^2$ at zero total momentum. Since $\log P_m=\tfrac12\operatorname{Tr}\log D_W$, the Taylor coefficient is $\tfrac14\operatorname{Tr}(S D''- S D'S D')$ for $S=D_W(I)^{-1}$. Each term has a minus sign multiplying $\sum_j\operatorname{tr}_{\rm ad}T_j^2=-6$. The resulting coefficient is
$$
 \frac32\int\frac{d^4k\,d^4p}{(2\pi)^8\hat k^2}
  \sum_{\mu\;\mathrm{axes}}\operatorname{tr}_4\!\left[
  S(p)(P_\mu^-e^{ip_\mu}+P_\mu^+e^{-ip_\mu})
  +S(p)V_\mu(p,k)S(p+k)V_\mu(p,k)\right].
$$
Both integrals are over centered Brillouin tori. The fixed-mass inverse is bounded, and $1/\hat k^2$ is integrable in four dimensions. Equivalently one can resum the Gaussian hopping Hessians by the matrix geometric series. In infinite volume the local Gaussian expansion has mean squared maximal link angle on the $n$ box bounded by a polynomial in $n$, giving absolute convergence of its differentiated hopping series via the same estimates.

**A nonzero limit at large mass.** Through length four the only gauge-dependent closed hops are plaquettes; immediate reversals vanish by $P_\mu^-P_\mu^+=0$. For $\mu\ne\nu$, $\operatorname{tr}_4(P_\mu^-P_\nu^-P_\mu^+P_\nu^+)=-1/2$ by the Clifford relations. Each unoriented plaquette has eight starting-point and orientation choices, so its term in $\log P_m$ is $h^4\operatorname{tr}_{\rm ad}U_P/2$. In fundamental quaternion coordinates $\operatorname{tr}_{\rm ad}U_P=3-4|v_P|^2$. Since $\beta=4/g^2$ and $\beta\mathbb E|v_P|^2\to3/2$, the coefficient per one of six plaquettes per site is $-3h^4/4$. Odd local powers vanish by lattice parity. The Gaussian bounds above have constants independent of $h$ in the individual $H^n$ coefficients. Hence the full order-$g^2$ coefficient is analytic in $|h|<1/4$, with
$$
 -\frac92 h^4+O(h^6).
$$
It is strictly negative for sufficiently large fixed positive mass, and its zeros at finite positive masses, if present, are isolated. This is a massive cutoff pressure term.
