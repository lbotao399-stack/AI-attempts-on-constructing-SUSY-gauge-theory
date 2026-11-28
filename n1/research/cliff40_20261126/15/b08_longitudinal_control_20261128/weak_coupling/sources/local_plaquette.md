# The scalar test with a single spatial plaquette at each gluino

Use the Wilson measure, spin structure, mass and time separation of [the two-mass calculation](README.md). Replace each spatial winding row by $h=(U_p-U_p^{-1})/2$ for the oriented $12$ plaquette $p$ based at that gluino site. The color insertion at the plaquette base is $-\operatorname{tr}_{\mathbf2}(h\lambda)$, with the same gluino generators as in the Wilson action. The real Pauli norm squared of $h$ is $-\operatorname{tr}(h^2)/2$. The associated inner product is $-\operatorname{tr}(hh')/2$. Take the same spatial position at both times and the real spin trace divided by four. Write $G_{p,s}(m,g)$ for the resulting vacuum-normalized physical two-gluino correlation with the oriented complete minor. Both odd fields have bounded support on one elementary square.

**Proposition.** At each fixed $N\ge3$ and $1\le s<N/2$, there exist $\epsilon_N,g_N>0$ such that $G_{p,s}(m,g)>0$ whenever $|m|<\epsilon_N$ and $0<g<g_N$.

Let $G_s^{\rm free}(m)$ be the spin scalar $\tfrac14\operatorname{Re}\operatorname{tr}_{\rm spin}D_W(m;1)^{-1}((0,\boldsymbol 0),(s,\boldsymbol 0))$ for **one** adjoint color. Both positions here are single sites. For $k$ on the periodic four-dimensional momentum grid let $s_\mu(k)=2-2\cos k_\mu$ in each lattice direction and $s(k)$ be their sum. Then uniformly on a sufficiently small closed mass interval around zero,
$$
 \lim_{g\downarrow0}g^{-2}G_{p,s}(m,g)=
 \frac{G_s^{\rm free}(m)}{4V}
 \left[1+3\sum_{\substack{k\ne0\\\mathrm{periodic\ lattice\ momenta}}}
           \frac{s_1(k)+s_2(k)}{s(k)}\cos(sk_0)\right]. \tag{7}
$$

**Proof.** Write a small plaquette logarithm in the Wilson generators $T_i=-i\sigma_i/2$. Its generator coordinates yield one half as large a vector in the Pauli norm of the row. The product of the two rows therefore supplies the factor $1/4$ in (7). At each central orbit the spin-scalar complete minor before inserting the two color rows is $P_m(1)G_s^{\rm free}(m)I$ in color. It tends uniformly to this value in the shrinking central coordinates at bounded rescaled variables. The normalized vacuum denominator contributes $P_m(1)$ times the pure-gauge logarithmic residue.

For any fundamental $SU(2)$ plaquette, $|h|^2=1-(\operatorname{tr}U_p/2)^2\le2(1-\operatorname{tr}U_p/2)$. Thus the product of row norms is bounded by a constant times $S_W$ on the entire integration domain. All open-index complete minors are bounded at this fixed period, including on exceptional flats. Since $S_W e^{-S_W/g^2}\le Cg^2 e^{-S_W/(2g^2)}$, the regular charts away from the sixteen centers and the cores $r<\sqrt g$ contribute at most $C_Ng^{d+8}$. Divide by $g^{d+8}\log(1/g)$, with $d=9(V-1)$. On each logarithmic annulus the cone variables of (3) give uniform integrable Gaussian moments. First truncate the log variable $\lambda$ to a compact subinterval of $(0,1/2)$, then exhaust it using the same bound. Mass derivatives of the open-index minor are bounded as well.

At $r=g^\lambda$, $Y=g y$, $z=(g/r)v$, the plaquette logarithm divided by $g$ tends to the sum of the ordinary lattice curl of $y$ and the constant commutator. To see the latter limit at $Y=0$, the group commutator logarithm has leading term $[A_1,A_2]$, with error bounded by $C_N r\,|[A_1,A_2]|$ on the small chart (integrate the commutator of the two one-parameter subgroups, or expand its convergent Lie series). Perpendicular-perpendicular terms divided by $g$ vanish since $g/r^2\to0$. Differentiating the plaquette product once in $Y$ gives the ordinary curl at $A=0$; the correction is bounded by $C_N(r\|Y\|+\|Y\|^2)$. A simultaneous sign of the constant and nonconstant curvature depends on plaquette orientation and cancels in the product. The two limiting Gaussians are centered and independent by the action computation in (3).

For the nonconstant fields, the transverse Wilson Gaussian has covariance $1/s(k)$ on the orthogonal complement to the gradient in each color. The $12$ curl kills the gradient and its squared norm as a row is $s_1(k)+s_2(k)$. The two faces have equal orientation and differ by $s$ temporal steps, giving the factor $\cos(sk_0)$. The inverse discrete Fourier transform contributes $1/V$. The color trace gives three copies.

For the constant fields let $l$ be the four-component vector of longitudinal coefficients divided by the longest row length, with longest entry one, and let $n$ be its unit color axis. In each of the two perpendicular colors the commutator maps the three remaining rescaled components $v$ to $l\wedge v$, setting the longest component of $v$ to zero; cross product by $n$ is an isometry on its perpendicular plane. The map to $l\wedge l^\perp$ is bijective because its kernel before fixing that component is the line of $l$. The Gaussian action is $V|l\wedge v|^2/2$. After normalization its image has covariance $1/V$ times orthogonal projection onto this three-dimensional space of two-forms. With $u=l/|l|$, the squared projection of the unit $12$ two-form is $u_1^2+u_2^2$. The four longest-row sectors with density $d^3l/(1+|l_{\rm other}|^2)^2$ induce the uniform direction modulo overall sign on the unit three-sphere by radial projection as in (3). Hence each $u_i^2$ averages to $1/4$. Tracing the two perpendicular colors gives $2(1/4+1/4)/V=1/V$. This mode is constant at both times. This proves (7).

For its sign, fix a nonzero spatial momentum $\boldsymbol k$ and let $t$ be the sum of its three spatial $s_i$. The periodic temporal inverse of $t+2-T-T^{-1}$ at time separation $s$ is
$$
 \frac{u^s+u^{N-s}}{(u^{-1}-u)(1-u^N)}>0,\qquad
 0<u<1,\qquad u+u^{-1}=t+2 .
$$
Here $T$ is the periodic scalar time shift. Consequently the nonconstant sum in (7) is nonnegative and strictly positive from momenta with $s_1+s_2>0$. At zero spatial momentum the magnetic curl contributes zero. For the fermion $G_s^{\rm free}(0)$ the point source gives equal positive weight $1/N^3$ to each spatial momentum. The zero spatial momentum contributes $f_s(0)=0$; every nonzero spatial momentum gives a strictly positive spin scalar by the antiperiodic time kernel in [§3](README.md#3-sign-of-the-color-trace). Thus (7) is strictly positive at $m=0$. Uniform convergence and continuity give the asserted interval.

**Support of any flat-sensitive one-gluino row.** Let a separately gauge-invariant insertion be linear in gluinos with coefficients depending only on links of a finite connected graph and color-singlet external data. At a flat field where every graph cycle has central holonomy, put the graph tree in identity gauge. All other graph links are then central. An arbitrary common $SU(2)$ rotation fixes those inputs and rotates each remaining adjoint gluino. Invariance and independence of the Grassmann components force every color coefficient to vanish. A gluino outside the graph is subject to its own independent site rotation. In particular, a nonzero value on an unfluxed flat field requires a graph cycle with noncentral holonomy; on the periodic lattice its winding is nonzero and its length is at least $N$. This argument concerns separately gauge-invariant one-gluino fields, including the fields in (7). A two-gluino trace joined by an open transporter has different endpoint transformation properties.

## Growing separation after the weak-coupling limit

Take $s/N\to\tau$ with $0<\tau<1/2$. For a nonzero three-dimensional momentum $x\in2\pi\mathbb Z^3$ set
$$
 K_\tau(x)=\frac{e^{-\tau|x|}-e^{-(1-\tau)|x|}}{1+e^{-|x|}} .
$$
Two positive finite constants enter the root of this **local** condition:
$$
 \begin{aligned}
 D_\tau&=\sum_{\substack{x\in2\pi\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}
 K_\tau(x)\frac{|x|^4+\sum_{i\,\mathrm{spatial\ axes}}x_i^4}{16|x|},\\
 A_\tau&=\frac{1-2\tau}{4}+
 \sum_{\substack{x\in2\pi\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}
 \frac{K_\tau(x)}{2|x|}.
 \end{aligned}
$$
For each $M>D_\tau/A_\tau$ and all sufficiently large $N$, there is a unique simple mass zero $m_{p,N}(g)$ of the local scalar condition in $[-M/N^4,0]$ for sufficiently small positive $g$ at that $N$. It obeys
$$
 \lim_{N\to\infty}N^4\lim_{g\downarrow0}m_{p,N}(g)=-D_\tau/A_\tau<0. \tag{8}
$$
At each of those fixed periods the inner limit is a strictly negative free spin-scalar zero. In particular this is compatible with the open interval about $m=0$ in the proposition.

**Proof.** Put $m=\zeta/N^4$ for $|\zeta|\le M$. For each nonzero spatial momentum $k=x/N$ in a centered Brillouin zone, let $w=\sum_{i\,\mathrm{spatial\ axes}}(1-\cos k_i)$, $b=1+m+w$ and $S^2=\sum_{i\,\mathrm{spatial\ axes}}\sin^2 k_i$. The unique $E>0$ satisfies $2b\cosh E=b^2+1+S^2$. The exact momentum contribution to the separated spin scalar, before the factor $N^{-3}$, is
$$
 a\,\frac{e^{-sE}-e^{-(N-s)E}}{1+e^{-NE}},
 \qquad
 a=\frac{b^2-1-S^2}{4b^2\sinh E},\qquad \partial_m E=2a . \tag{9}
$$
Indeed (9) is the antiperiodic image sum in §3 of the main proof, with the mass added to $b$. The numerator before dividing by $4b^2\sinh E$ equals
$$
 w^2+\sum_{i\,\mathrm{spatial\ axes}}(1-\cos k_i)^2+2m(1+w)+m^2 .
$$
For fixed $x\ne0$, $NE\to |x|$ and $N^4$ times this numerator tends to $(|x|^4+\sum_{i\,\mathrm{spatial\ axes}}x_i^4)/4+2\zeta$, uniformly on the stated interval. Thus $N^3a$ tends to the coefficient of $K_\tau(x)$ in $D_\tau+\zeta A_\tau$. Since
$$
 \partial_m a=\frac{1}{2b\sinh E}
 -a\left(\frac{2}{b}+\coth E\,\partial_m E\right),
$$
$N^{-1}\partial_m a\to1/(2|x|)$. Differentiation of the time factor in (9) costs at most $C N e^{-cN|k|}|\partial_m E|$ in this regime.

For domination, $c|k|\le E\le C|k|$ for all nonzero grid momenta at sufficiently large $N$. Near zero use $\cosh E-1=((w+m)^2+S^2)/(2b)$ and $|m|\le C_M|k|^4$; off zero compactness gives a positive lower bound even when some momentum equals $\pi$, by $w>0$. It follows that $|a|\le C_M|k|^3$ and $|\partial_m a|\le C_M/|k|$. For all large $N$, the time factor and its $E$ derivative are bounded by $Ce^{-cN|k|}$ and $CN e^{-cN|k|}$ respectively. Extend missing grid terms by zero on $2\pi\mathbb Z^3$. After scaling, each term and its $\zeta$ derivative are bounded by $C_M(1+|x|^6+|x|^{-1})e^{-c|x|}$ for $x\ne0$. This is summable. For $x=0$ the contribution to $N^6 G_s^{\rm free}$ is $N^3f_s(\zeta/N^4)$. By (1) it converges in $C^1$ to $(1-2\tau)\zeta/4$ (on this interval the differentiated powers have uniformly bounded second derivative by $C N^2$). Consequently
$$
 N^6G_s^{\rm free}(\zeta/N^4)\longrightarrow D_\tau+\zeta A_\tau
 \quad\text{in }C^1([-M,M]).
$$
Every $K_\tau(x)$ is strictly positive. The affine limit has positive slope and opposite signs at $-M$ and zero, hence the scaled free root in $[-M,0]$ exists, is unique there and tends to $-D_\tau/A_\tau$.

Finally (7) holds in $C^1$ on $[-1/4,1/4]$ at each fixed $N$: at the central thermal field the Wilson matrix has no kernel on this real interval (a free zero would require all four sines to vanish and $m$ to cancel the sum of Wilson terms; antiperiodic time excludes the all-zero momentum). The open-index minors and their mass derivatives are bounded on the compact link set, and the positive central Pfaffian has a strictly positive minimum on the closed interval at that $N$. Differentiate the quotient of the two pure-gauge integrals in the cone proof. The prefactor of $G_s^{\rm free}$ in (7) is positive and independent of $m$. For each of the above large but fixed periods, positive derivative and opposite endpoint signs persist for small positive coupling, and the unique zero tends to the free zero. This proves (8). The proof gives no common lower bound on the allowable coupling as $N$ grows.

At $N=3,s=1$ the magnetic prefactor in (7) is $19/324$, and $G_1^{\rm free}(0)=2466201/136929793$. Thus $\lim_{g\downarrow0}g^{-2}G_{p,1}(0,g)=15619273/14788417644$. [Exact Fourier and time-shift replay](verify_roots.py)

For the order of limits in (8), the local two-point coefficient itself has the following limit on each bounded interval of $\zeta$:
$$
 \lim_{N\to\infty}N^{10}\lim_{g\downarrow0}\frac{G_{p,s}(\zeta/N^4,g)}{g^2}
 =\frac{D_\tau+\zeta A_\tau}{4}
 \left[1+3\sum_{\substack{x\in2\pi\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}
 \frac{x_1^2+x_2^2}{2|x|}
 \frac{e^{-\tau|x|}+e^{-(1-\tau)|x|}}{1-e^{-|x|}}\right].
$$
Indeed for each nonzero spatial momentum $k=x/N$ the temporal sum in (7) is $N$ times the periodic temporal Green function displayed above, multiplied by $s_1+s_2$. Its decay exponent $-\log u$ satisfies $c|k|\le-\log u\le C|k|$. For $x\ne0$ the resulting terms are bounded by $C|x|e^{-c|x|}$ uniformly for large $N$. Their limits give the bracket. The zero spatial mode of the nonconstant curl has zero coefficient.

The leading mass also depends on the chosen separation. For $0<\tau\le1/4$ the difference $|K_\tau(x)-e^{-\tau|x|}|$ is bounded by $2e^{-3|x|/4}$. Thus the image corrections to $D_\tau,A_\tau$ are bounded as $\tau\downarrow0$. In the remaining spatial sums scale $x$ by $\tau$ and take Riemann integrals with density $(2\pi)^{-3}$. The angular mean of the sum of fourth powers of the three unit-vector components is $3/5$ because one component has uniform density $1/2$ on $[-1,1]$. For the integrable singularity $1/|x|$ the sum on a scaled ball of radius $\epsilon$ is bounded by $C\epsilon^2$ by summing lattice shells. Hence
$$
 \lim_{\tau\downarrow0}\tau^6 D_\tau
 =\frac{4\pi}{(2\pi)^3}\frac{1+3/5}{16}\int_0^\infty r^5e^{-r}dr
 =\frac{6}{\pi^2},\qquad
 \lim_{\tau\downarrow0}\tau^2 A_\tau
 =\frac{4\pi}{2(2\pi)^3}\int_0^\infty re^{-r}dr
 =\frac1{4\pi^2}.
$$
In particular $\lim_{\tau\downarrow0}\tau^4 D_\tau/A_\tau=24$. A single separation-independent coefficient of $N^{-4}$ cannot cancel this scalar Wilson artifact at every fixed separation fraction.
