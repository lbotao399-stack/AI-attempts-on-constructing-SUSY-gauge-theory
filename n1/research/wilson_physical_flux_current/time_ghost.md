# The time-vector component of two global SUSY ghosts

Use the original Wilson action, link and gluino variation, Euclidean spin frame and charge matrix $C$ of [the finite Ward identity (15)–(22)](../stage30_20261124/wilson/ward/current_and_ward.md). Numerical commuting spinor profiles are constant on the spatial slice being tested and have the prescribed antiperiodic continuation. Select the time-vector component of the anticommutator by contracting its two spinor coefficients with $\gamma_0 C^{-1}/4$ in trace order. In particular this contraction sends $C\gamma_\nu$ to $\delta_{0\nu}$. Denote the selected even variation by $\delta_0$.

For every gauge-invariant smooth function $f$ of the spatial links on that slice,
$$
 \delta_0 f
 =\sum_{\substack{x,i,m\\\mathrm{sites,\ spatial\ axes,\ color\ axes}}}
    F_{0i}^{m}(x)D_{x,i}^m f,qquad
 D_{x,i}^m=L_{(x,i)}^m+R_{(x-e_i,i)}^m .
 \tag{49}
$$
Here $L,R$ differentiate left and right multiplication by $\exp(tT_m)$ for $T_m=-i\sigma_m/2$, $e_i$ is the unit coordinate displacement, and $F_{0i}$ is the original four-leaf clover. The identity holds at arbitrary fields, spacing, coupling and mass.

**Endpoint cancellation.** Write $a_{x,\mu}^\xi$ for the endpoint Lie-algebra matrix $g(\lambda_x^T C\gamma_\mu\xi_x)/2$ using the original color contraction. On a stored link $U:x\to y$ in direction $\mu$, $Q_\xi U=a_{x,\mu}^\xi U+Ua_{y,\mu}^\xi$. The graded product rule in the two orders gives
$$
 \{Q_\xi,Q_\zeta\}U
 =(Q_\xi a_x^\zeta+Q_\zeta a_x^\xi-\{a_x^\xi,a_x^\zeta\})U
 +U(Q_\xi a_y^\zeta+Q_\zeta a_y^\xi+\{a_y^\xi,a_y^\zeta\}).
$$
The mixed endpoint products cancel. The source Clifford identities give $Q_\xi a^\zeta+Q_\zeta a^\xi=\xi^TC[\gamma(F),\gamma_\mu]\zeta/2=(\xi^TC\gamma^\nu\zeta)F_{\nu\mu}$. The projected bilinear on a spatial link equals $-(g^2/16)\lambda^{rT} C\gamma_0\lambda^s[T_r,T_s]$ at each endpoint, contracting the two color coordinates against the generator commutator. Indeed $\gamma_i\gamma_0\gamma_i=-\gamma_0$ for every spatial $i$. The endpoint difference is thus a site gauge transformation with the same parameter in all spatial directions. This proves (49). Before the vector projection, the bilinears telescope along any straight spatial segment. A closed path retains one difference of endpoint matrices per change of axis. Its canonical two-row operator has norm at most $C_R g^2 k\|\xi\|\|\zeta\|$ for $k$ such turns in a fixed representation $R$, uniformly in path length. [Endpoint and corner proof](link_ghost_review.md)

**Which generator acts on the spatial slice.** In the physical transfer write $K$ for the gauge convolution, $B$ for the positive spatial gauge–Fock density, and $G=B^{1/2}K^{1/2}$. For an ordinary spatial multiplier $h$ the original marked step is $T_h=K^{1/2}BhK^{1/2}$. In (49) each electric clover differentiates the two neighboring kinetic kernels. With $D$ running over the generators in (49),
$$
 W_f=\frac{1}{\beta}\sum_D\{D,T_{Df}\}
 =G^\dagger[J,f]G,qquad
 J=\frac{B^{1/2}\mathcal L B^{-1/2}+B^{-1/2}\mathcal L B^{1/2}}{2\beta},
 \qquad \mathcal L=\sum_D D^2 .
 \tag{50}
$$
Here $\beta=4/g^2$, brackets are operator commutators, and the braces in the first expression are ordinary anticommutators. Work on smooth functions of the compact spatial links with values in the finite Fock space, then impose the Gauss projection on the contracted expressions. To check the middle equality, commute $D$ through $K^{1/2}$ and expand the two derivatives in $\{B,[D^2,f]\}/2=\{D,B(Df)\}$. The identity preserves the original ordering of all four temporal leaves. Consequently for a second scalar multiplier $h$,
$$
 [[J,f],h]=\frac{2}{\beta}\sum_D (Df)(Dh).
 \tag{51}
$$
This bounded multiplication form tests the dressed transfer representative. Its two orderings are canonical slice matrix elements; a coincident raw clover product has its own insertion rule.

Let $f_l=\cos(l\theta)$ for integer $l\ge2$, with $e^{\pm i\theta}$ the holonomy eigenvalues of one elementary spatial square. At each of its four corners two site-axis derivatives contribute, with color-summed square $l^2\sin^2(l\theta)/4$ apiece. Denote the physical ground expectation by angle brackets, the log of the vacuum-normalized time transfer by $-a_tH$, and the positive temporal spacing by $a_t$. Then
$$
 \langle[[J,f_l],f_l]\rangle=\frac{4l^2}{\beta}\langle\sin^2(l\theta)\rangle,qquad
 \langle[[-a_tH,f_l],f_l]\rangle=2a_t\langle f_l H f_l\rangle .
$$
The second expression is a quadratic form in the ground vector. The [square spectral estimate (45)–(47)](infinite_volume_time.md) gives $\langle f_l^2\rangle\to1/2$ and normalized mean energy divided by $l\log(l/\beta)/a_t$ tending to four. For the latter step integrate the exponential upper spectral tail given by the inverse-half moment beyond $(4+\epsilon)l\log(l/\beta)$; concentration alone would not control the mean. Therefore, with the limits uniform in the stated spatial boxes and ground mixtures,
$$
 \lim_{l/\beta\to\infty}
 \frac{\beta\log(l/\beta)}{l}
 \frac{\langle[[J,f_l],f_l]\rangle}
      {\langle[[-a_tH,f_l],f_l]\rangle}=\frac12 .
 \tag{52}
$$
This also holds along every fixed-spacing ground-state spatial subsequence. In each finite volume $f_l\Omega$ belongs to the inverse-half-transfer domain by (47)'s proof, so (52) tests the actual dressed mark. A scalar normalization, including one depending on the bare mass or spacing, cannot identify it with the physical Hamiltonian derivation on all spatial Wilson polynomials at that regulator. The witnesses have increasing energy. [Independent transfer and domain check](ghost_time_review.md)

**Soft physical modes.** In temporal gauge linearize the links about the identity with spatial potentials $A_i$ at bond midpoints. For either time exponential of a transverse Wilson mode at nonzero spatial momentum $k$, put $\widehat k_i=2\sin(k_i/2)$, $q=\sum_{i\,\mathrm{spatial\ axes}}\widehat k_i^2$ and $E=2\operatorname{arsinh}(\sqrt q/2)$ in lattice units. The free Wilson equation is $2\cosh E-2=q$. Each temporal clover gives the average of central time differences on the outgoing and incoming parallel links. Adding the two endpoints of a given link therefore gives
$$
 \delta_0 A_i
 =2\cos^2(k_i/2)\,\partial_t^c A_i
 =2(1-\widehat k_i^2/4)\frac{\sinh E}{E}\,\partial_t A_i .
 \tag{53}
$$
The last derivative is that of the continuous exponential interpolating this free solution. For $0<q\le1$, $E^2\le q$ and $0\le\sinh(E)/E-1\le q(\sinh1-1)<q/4$, by the power series. Thus the multiplier relative to $2\partial_t$ differs from one by at most $q/4$, also after orthogonal projection onto the transverse space. The result is for the linearized gauge field; the graded derivation then acts on products by the product rule.

At even spatial period take temporal links equal to one, $U_1(x,t)=\exp(ip\theta_t\sigma_3)$, $U_2(x,t)=\exp(-ip\theta_t\sigma_3)$ with $p=(-1)^{x_1+x_2}$, and all other spatial links equal to one. In each electric clover the temporal differences on a bond and its parallel neighbor have opposite phases, so (49) vanishes identically for arbitrary $\theta_t$. The elementary spatial plaquette half-trace is $\cos(4\theta_t)$. In the transverse linearized equation $q=8$. Its solution on infinite time or an interior time interval, $\theta_t=z\exp[-t\log(5+2\sqrt6)]$, gives a nonconstant quadratic coefficient $8\exp[-2t\log(5+2\sqrt6)]$ in the plaquette deficit. This explicitly tests a gauge-invariant quadratic observable on the hard-mode equation of motion. [Independent soft and hard mode calculations](ghost_momentum_review.md) · [A finite-range improvement](walk_ghost.md)
