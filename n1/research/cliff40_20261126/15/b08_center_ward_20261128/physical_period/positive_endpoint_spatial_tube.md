# Spatial localization at the physical positive-mass Ward separation

Issue 149, Wilson–Majorana B08.3.4. Li Botao, human operator. OpenAI Codex, calculation on `1c0e142`. Fix $m=1/2592$, $M=\log(1+m)$, $t=N/3$ and $g^2=K/\log N$ with fixed $K>0$. Let $\lambda$ be the smaller of the two least eigenvalues of the [original projected physical Gram matrices](../reviews/positive_endpoint_frequency.md). In each history use the point source at zero and its full spatial sink sum. For an integer $4\le R\le N/12$, keep sink sites within periodic spatial maximum distance $R$ and cut the **valence** Wilson hops leaving
$$
 [-R,t+R]\times[-R,R]^3 .
$$
The original diagonal, source clovers, seam and signed vacuum weight remain as prescribed. Keep one neighboring layer of gauge links for clover leaves. Each of the six normalized rows changes by at most
$$
 C_m N^9 e^{-Mt}\exp[-mR^2/(128N)] .                                      \tag{1}
$$
The constant is independent of the gauge field and $N$. The physical row here means the average of the fixed-link contraction. The bare mass is positive, so the vacuum is positive on all links. The cut inverse is defined by ordinary compression and uses only links inside its box.

## Sharp tilt of the fine Wilson operator

Lift the torus gauge field periodically to the infinite lattice before summing spin-seam images. In direction $\mu$ let $U_\mu$ denote the covariant unitary shift and $H_\mu=(U_\mu+U_\mu^*)/2$. Under a constant exponential tilt $k$, the two shifts acquire weights $e^{k_\mu}$ and $e^{-k_\mu}$. A phase in either shift may be included in $U_\mu$. In a choice of the sign of $k$, the tilted Hermitian part is
$$
 \operatorname{Re}D_m(k)=mI+
 \sum_{\mu\ {\rm lattice\ axes}}[I-(\cosh k_\mu I+\gamma_\mu\sinh k_\mu)H_\mu].
$$
The parenthesized spin matrix has eigenvalues $e^{\pm k_\mu}$, commutes with $H_\mu$, and $I-H_\mu\ge0$. Replacing each $H_\mu$ by $I$ lowers the form. The Clifford anticommutators therefore give the fieldwise lower bound
$$
 m-\sum_{\mu\ {\rm lattice\ axes}}(\cosh k_\mu-1)
 -\sqrt{\sum_{\mu\ {\rm lattice\ axes}}\sinh^2 k_\mu}.                   \tag{2}
$$
The flat zero-momentum spin symbol attains this lower bound. The same form proof works with Dirichlet faces, since each compressed shift remains a contraction commuting with the spin matrices. No commutation between different gauge transports was used.

When (2) is at least $h>0$, the inverse norm is at most $1/h$, including on the infinite cover since the adjoint has the same real-part floor. For the lifted infinite inverse, first conjugate by the unitary phase $e^{\mathrm i s k\cdot x}$. Continue this bounded-inverse kernel identity analytically from the imaginary axis to real tilt one in the complex scalar multiplying $k$. The bound (2) holds in the intervening strip by evenness and monotonicity, with the imaginary part absorbed in the shifts. Each matrix element from zero to $x$ is bounded by $h^{-1}e^{-k\cdot x}$ with the shift sign chosen accordingly. Choosing the sign separately on each axis gives decay in the sum of the absolute coordinate displacements. Summation of these absolutely convergent cover kernels with the original antiperiodic temporal image signs gives the torus inverse, by applying its defining Wilson equation. The spatially open inverse needs only the temporal images when time is periodic. On a fully open box the exponential conjugation is already a bounded finite-dimensional operation.

Set $b=mR/(64N)$ in each spatial direction and $k_0=M-32b^2/m-1/N$ in time. For all sufficiently large $N$, $k_0\ge M/2$, $0<b<1$ and $\sinh k_0\ge m/4$. At $b=0$ the margin is $e^M-e^{k_0}\ge M-k_0$. Restoring the three spatial tilts costs at most
$$
 3b^2+\frac{3(2b)^2}{2\sinh k_0}\le (3+24/m)b^2\le32b^2/m .
$$
Here $\cosh b-1\le b^2$, $\sinh b\le2b$ on $[0,1]$. Thus $h=1/N$ works. The sum of all periodic image factors costs at most $2/(1-e^{-k_0N})$ in time and $2/(1-e^{-bN})$ per spatial direction after extracting the exponential of the minimum periodic displacement. These factors are bounded in terms of $m$ for $R\ge4$. A displacement of at least $R$ in one spatial coordinate in addition to a total temporal distance at least $t-1$ consequently gains at least $mR^2/(128N)$ over $Mt$, up to an additive constant. This follows from $bR-(32/m)b^2N=mR^2/(128N)$.

## The cut propagator and the physical normalizer

For omitted sink sites apply that bound directly. Inside the spatial cube, use the resolvent identity between the original torus inverse and its direct-sum compression on the cube and its complement. The cut inverse propagates from the source to the inner boundary site, the removed hop has norm at most one, and the original inverse propagates from its outer endpoint to the sink. The spatial side of a boundary hop is already at distance $R$ from the source. The sum of the two minimum periodic time distances is at least $t-1$. The product therefore obeys the same gain, with a prefactor $C_m N^2$. Next cut time in the spatially open inverse. The open time interval contains every marked fermion and extends by $R$ beyond both endpoints. At either removed time face the sum of the open source-leg time distance and the periodic sink-leg time distance is at least $t+2R-2$ for the three Ward cuts, since $R\le N/12$. The purely temporal tilt $k_0=M-1/N$ has floor $1/N$ by (2). Its extra time gain is at least as large as the spatial gain in (1), up to a constant. The number of oriented boundary hops is at most $8N^4$; there are at most $N^3$ sink sites. The clover, spin and color contractions have bounded norms at each site. This proves (1), also for projected full, electric and magnetic selfcorrelations. Integrating the normalized October gauge transitions with unit terminal observation preserves these estimates.

Each full row is bounded by $C_m N^4e^{-Mt}$ already from the temporal tilt, the three spatial sums and a fixed number of displacements. Each cut row is bounded by $C_mN^9e^{-Mt}$ by (1). Telescoping the two independent histories bounds the error of either normalized Ward product by
$$
 C_m N^{18}e^{-2Mt}\exp[-m R^2/(128N)] .                                    \tag{3}
$$
The [actual zero-momentum frequency theorem](../reviews/positive_endpoint_frequency.md) gives $\log(\lambda e^{Mt})=o(N)$. For each fixed $p>0$, (3) divided by $\lambda^2$ is $o(N^{-p})$ as soon as
$$
 \frac{mR^2}{128N}\ \ge\ (p+20)\log N+2|\log(\lambda e^{Mt})| .
$$
A single sublinear radius suffices for **every** fixed $p$: replace $(p+20)\log N$ by $(\log N)^2$, take the square root of the resulting right side times $128N/m$ and round upward. Eventually this radius lies below $N/12$. Thus the sign comparison at the correct physical separation can be evaluated, to superpolynomial accuracy in units of the squared least physical spin norm, using the original gauge marginal on a tube of $o(N^4)$ fine sites in each independent history. The sea and its marginal remain those of the full torus. A strict margin for the retained spin ordering is still needed. [Exact noncommuting tilt check](check_spatial_tilt.py) · [Original positive-endpoint sign test](positive_mass_spin_order.md)
