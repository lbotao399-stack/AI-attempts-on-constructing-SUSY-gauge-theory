# Magnetic supercurrent and axial Ward displacements on three spatial diagonals

Use the [two-current magnetic estimator](magnetic_ward_tuning_root.md) at spatial displacement $x=R n$ with $n$ having respectively one, two or three components equal to one and the remainder zero. Set $u=n/|n|$ using the spatial Euclidean norm. Rotate the original magnetic spectator blade from $\Gamma_3$ to $\Gamma(u)=u_i\Gamma_i$, and its vector projection to $\gamma(u)$. The scaled limit in the magnetic result holds at $r=|n|$ by ordinary continuum rotation of its magnetic kernels. On its common signed window the bare roots of these three magnetic two-current conditions obey respectively

$$
 m_{\rm mag}=-72R^{-4}+o(R^{-4}),\qquad
 m_{\rm mag}=-306R^{-6}+o(R^{-6}),\qquad
 m_{\rm mag}=\tfrac83 R^{-4}+o(R^{-4}).
$$

On the single spatial axis, at the same displacement and on the same gauge-running sequence, any corresponding bare roots of the [original singlet axial condition](signed_singlet_axial_ward_zero.md) and of this magnetic condition satisfy

$$
                    m_{\rm ax}-m_{\rm mag}=196992 R^{-10}+o(R^{-10}).
$$

**Exact free reduction.** Let $M$ be the matrix of lattice magnetic clover covariances per color and $S=sI+\gamma_i v_i$ the free Wilson propagator at this same-slice separation. Reflection makes the time component of its vector part zero. Use $\nabla_i^c$ for the centered fine difference. The exact infinite lattice Maxwell clover satisfies $\sum_i\nabla_i^c M_{il}=0$. Indeed the clover multiplier on $B_i$ in face-centered Fourier coordinates is $\cos(p_j/2)\cos(p_k/2)$ for its two face axes $j,k$. Multiplication by $\sin p_i$ gives $2\sin(p_i/2)\prod_{h=1}^3\cos(p_h/2)$. The common cosine product multiplies the exact midpoint curl Bianchi identity. This also holds at all momenta where one of the cosines vanishes.

Write $J=\gamma_1\gamma_2\gamma_3$, so $\Gamma_l=J\gamma_l$ and $J^2=-I$. With the barred spectator blade $-J\gamma(u)$, the $\gamma(u)$ projection of the supercurrent scalar propagator is $-\delta_{li}s$ for spin coefficient $-\Gamma_l\gamma_i$. The vector propagator has zero spin trace in that projection. The mixing projection vanishes identically: for its scalar propagator the trace reduces by cyclicity to $\operatorname{tr}[\gamma_j J]$ and for its vector propagator it has odd Clifford degree. The mass-insertion projection is $v_l$. For each split direction its actual backward difference is exactly the centered gluino difference times the original clover covariance plus the centered clover covariance difference times the original gluino. The latter cancels by the discrete Bianchi identity after the direction sum. Thus the vector-projected fitting equation in the free lattice reads

$$
                b_{\rm mag}= -\frac{(Mu)\cdot\nabla^c s}{(Mu)\cdot v} .
$$

Coordinate permutations among occupied axes and reflections of the unoccupied axes make $v,\nabla^c s$ and $Mu$ parallel to $u$ on all three diagonals. For $Mu$ the two axial-vector signs of the two magnetic fields cancel, so it transforms as an ordinary vector in this assertion. Its longitudinal coefficient is nonzero at large $R$ by the separated Maxwell limit. For $H_m$ the scalar Wilson denominator inverse, one has $s=(m+W)H_m$, $v_i=-\nabla_i^c H_m$. Write $v_1$ for any occupied-axis component and $(WS)_{v,1}$ for the vector component with a Wilson insertion. Therefore

$$
                     b_{\rm mag}=m+(WS)_{v,1}/v_1 .                  \tag{1}
$$

At bare zero its three leading values are exactly those in the [coordinate-difference calculation](axial_displacement_review.md), which computes this vector ratio independently. Uniformly for $|m|R\le1$, $|v_1|\ge cR^{-3}$ by the separated massive kernel with strictly negative radial scalar derivative. The mass-differentiated Fourier estimates there give $\partial_m b_{\rm mag}=1+O(R^{-1})$. The free zero is consequently unique on this interval for large $R$. The exponentially accurate fixed-patch threshold of the axial proof may be imposed on all magnetic projections too: enlarge each finite $N_j$ before defining $L_N$. Their scaled two-by-two determinants are bounded away from zero uniformly for $|m|R\le1$. The uniform signed fitting errors are then $o(R^{-M})$ for every fixed $M$. Continuity gives a signed zero and every such zero on $|m|R\le1$ lies $o(R^{-M})$ from its respective free zero.

**The first difference between the two axis roots.** On the occupied axis write $v=v_1$. At the free magnetic zero equation (1) gives $(m+W)v=0$ in position-kernel notation. The exact free axial ratio then equals

$$
        b_{\rm ax}(m_{\rm mag})=\frac{s\,[(m+W)^2H_m](R e_1)}{s^2+v^2}.
$$

In the exact transverse integral of the [axis Fourier calculation](axial_displacement_review.md), write the transverse momentum as $t\omega/R$ with $|\omega|=1$, $t\ge0$. At $m R^4\to\nu$ the Wilson pole value times $R^4$ tends to $t^4 q(\omega)$ with $q=(1+\sum_i\omega_i^4)/8$. The sum is over the three transverse coordinate axes. The exact scalar pole integrand for $H_m$ converges after multiplication by $R^2$ to $t e^{-t}dt\,d\omega/(4\pi^2)$, where $d\omega$ is normalized sphere area. This limit admits all fixed polynomial weights used here. On a fixed small transverse neighborhood the transfer energy is bounded below by a constant times the transverse norm, and $1/\sinh E$ by a constant over that norm. The exact rational Wilson pole value is bounded there by $C(m^2+|p_\perp|^4)$. The rest of the compact zone has a positive energy gap. Dominated convergence applies after the rescaling. The sphere moments are

$$
 \mathbb E q=1/5,\qquad \mathbb E q^2=17/420,
$$

using $\mathbb E\omega_i^4=1/5$, $\mathbb E\omega_i^8=1/9$ and $\mathbb E\omega_i^4\omega_j^4=1/105$ for $i\ne j$. At the magnetic zero $\nu=-72$ the two scalar pole insertions and the leading vector are therefore

$$
 \begin{aligned}
 \lim R^6s&=(\nu+5!/5)/(4\pi^2)=-12/\pi^2,\\
 \lim R^{10}[(m+W)^2H_m](R e_1)&=(\nu^2+48\nu+9!\,17/420)/(4\pi^2)=4104/\pi^2,\\
 \lim R^3v&=1/(2\pi^2).
 \end{aligned}
$$

Hence $R^{10}b_{\rm ax}(m_{\rm mag})\to-196992$. The free axial mass derivative is $1+O(R^{-1})$ throughout the intervening region. The mean-value theorem and the preceding signed threshold comparison prove the stated bare-root difference, with no assumption of a signed-mass derivative bound. The [numerical check](verify_magnetic_axial_difference.py) evaluates the product formula at the magnetic zero without subtracting the two nearly equal fitted masses.

**Positive branch and physical separation.** On the three-axis spatial diagonal both signed roots have $m>0$ eventually. The original Wilson Hermitian part is then at least $mI$ at every gauge field. The oriented Pfaffian is strictly positive and the fixed-background inverse norm is at most $m^{-1}$. Along this branch the charge and spin-color rows therefore lie in the genuine positive local source domain. It is also possible to see what the measured zero implies at a fixed physical separation. Decrease the common window to $L_N\le N^{1/16}$, still tending to infinity. Exponentially weighting the nearest-neighbor Wilson matrix by the periodic graph distance to a fixed set changes its norm by at most $C(e^h-1)$ for exponent $h$. Taking $h=c m$ with $c>0$ small gives the original covariant inverse block bound $2m^{-1}\exp(-cm\,\mathrm{dist})$ on every background. Between two fixed-degree odd gluino clusters at separation at least $c_0N$, every Wick pairing has at least one cross propagator. Any fixed polynomial normalization in $N$ and bounded gauge coefficients is consequently dominated after the original positive vacuum integral by $\exp[-c' N/R^4]$ times a fixed polynomial. In particular these physically separated odd amplitudes vanish along the positive Ward roots. This distinguishes an actual zero on these gauge-running shrinking windows from a fermionically nontrivial critical trajectory at fixed physical separation.
