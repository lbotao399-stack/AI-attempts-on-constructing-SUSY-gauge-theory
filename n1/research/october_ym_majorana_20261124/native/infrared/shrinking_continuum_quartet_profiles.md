# Continuum four-gluino profiles on shrinking balls

Fix the physical flat torus and a radius $b$ less than one tenth of its injectivity radius. For a smooth unitary connection with physical curvature $F$, for every Dirac zero mode $\psi$, every center $x$ and $0<r\le b$, one has

$$
 \|\psi\|_{L^2(B_r(x))}^2\ \ge
 \exp\!\left[-C_b(1+\|F\|_\infty)\bigl(1+\log(b/r)\bigr)\right]
 \|\psi\|_{L^2(T^4)}^2 .                                             \tag{1}
$$

The constant is uniform in the bundle, center and connection. It also bounds the order of vanishing of a nonzero zero mode at each point by $C_b(1+\|F\|_\infty)$.

**Radial evolution.** Normalize the global squared norm to one. In the embedded ball $B_{4b}(x)$ use radial parallel transport in the unitary bundle and the spin identification with the round unit three-sphere. Write $s$ for the radius and $u=\log(s/b)$. The Euclidean polar Dirac formula, with the radial Clifford matrix factored on the left, gives for $v=s^{3/2}\psi$ the equation

$$
 \partial_u v=-D_{S^3,A(u)}v .                                        \tag{2}
$$

Indeed in an orthonormal polar spin frame the radial divergence gives $3/(2s)$, the tangential Dirac operator has factor $1/s$, and the radial component of the connection vanishes. Here $D_{S^3,A(u)}$ is the self-adjoint tangential operator on the full restricted spin bundle with unit-sphere measure. Its derivative is Clifford multiplication by the radial variation of the angular connection. In radial gauge that variation is the curvature evaluated on the radial vector $\partial_u$ and the angular vector. Both vectors have physical length at most $s$ for unit-sphere angular vectors. In particular $\|\partial_u D_{S^3,A(u)}\|\le C s^2\|F\|_\infty$ in operator norm.

Let $h(u)=\|v(u)\|_{L^2(S^3)}^2$. If the trace on one sphere vanished, the zero extension of the exterior spinor to its interior would solve the Dirac equation weakly across the sphere. Elliptic regularity and the [fixed-ball estimate](continuum_quartet_profile_lower.md) force that extended spinor to vanish everywhere. The original spinor would then vanish on an open ball, contradicting its normalization by the same estimate. Hence $h>0$. In the following display $D$ is the tangential operator of (2), and all inner products are on the unit sphere. Differentiating (2) twice gives

$$
 (\log h)'=-2\frac{\langle v,Dv\rangle}{h},\qquad
 (\log h)''=4\left(\frac{\|Dv\|^2}{h}
        -\frac{|\langle v,Dv\rangle|^2}{h^2}\right)
        -2\frac{\langle v,(\partial_u D)v\rangle}{h}
        \ \ge\ -C s^2\|F\|_\infty .                                  \tag{3}
$$

Since $(s^2)''=4s^2$ in $u$, $\log h+C s^2\|F\|_\infty$ is convex for sufficiently large universal $C$. Physical squared volume on an annulus is $h(u)\,ds$. The annulus $b<s<2b$ contains a ball of radius $b/4$, so the fixed-ball estimate gives one $s_1\in[b,2b]$ with $h(\log(s_1/b))\ge e^{-C_b(1+\|F\|_\infty)}$. Translation on the flat torus makes its constant uniform in $x$. Normalization supplies $s_2\in[3b,4b]$ with $h(\log(s_2/b))\le1/b$. The convex function has secant slope on these two radii at most $C_b(1+\|F\|_\infty)$, since $\log(s_2/s_1)\ge\log(3/2)$. Every secant slope to the left is bounded by this one. Hence, for $0<s\le b$,

$$
 h(\log(s/b))\ge\exp[-C_b(1+\|F\|_\infty)(1+\log(b/s))].
$$

Integrating in $s$ from $r/2$ to $r$ proves (1) after enlarging $C_b$. If all derivatives of orders less than $k$ vanish at $x$, smoothness at fixed connection gives squared ball norm $O_\psi(r^{4+2k})$. Taking $r\downarrow0$ in (1) bounds $4+2k$ by $C_b(1+\|F\|_\infty)$.

**Two physical bilinears.** Let the original nonnegative continuum multiplication profiles $f_N,h_N$ be bounded above by one. Suppose each is bounded below by $t_N>0$ on a ball of radius $r_N\le b$; the centers may vary and their supports may be disjoint. Apply (1) to every vector on the physical two-line quaternionic kernel. Each profile Gram is at least $t_N\exp[-C_b(1+\|F\|_\infty)(1+\log(b/r_N))]I$. Monotonicity of the mixed determinant on two lines, with the original $a^2$ and primed factor common, then gives

$$
 t_N^2 e^{-C_b(1+\|F\|_\infty)(1+\log(b/r_N))} w_{1,1}
           \ \le\ w_{f_N,h_N}\ \le\ w_{1,1}.                          \tag{4}
$$

The charge and chirality selection rule of the fixed-profile theorem extends this inequality to all fields. Both original admissible reconstructions satisfy $\|F\|_\infty\le C_b N^2$. Thus at any speed larger than $N^2(1+\log(b/r_N))+|\log t_N|$ in ratio tending to infinity, the two integrals on every measurable event or with any common nonnegative spectator have the same logarithmic rate. In particular, for $\log(b/r_N)=o(N^2)$ and $|\log t_N|=o(N^4)$, the normalized shrinking-profile insertions retain the original charge-one spatial action rate at speed $V=N^4$ and the exponential concentration of bounded microscopic curvature tests. For $r_N=bN^{-\gamma}$ with fixed $\gamma>0$ and fixed $t_N$, (4) costs at most $C_{b,\gamma}N^2(1+\log N)$ in the logarithm. These statements concern continuum multiplication on the unshifted kernel.
