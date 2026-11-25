# The spatial action law at the physical fluctuation scale

Use either [original native massless source integral](native_massless_source_pressure.md), with its determinant condition on the full finite row output. In each fine cell take its original nonnegative action density: integrate $\tfrac12|F_{\nabla'}|^2$ there and add the cell's squared scalar-filtered plaquette contributions, with the original corner weights. Their sum over cells is $S_g$. Multiply these cell masses by $\beta/V$ at their physical base points, with $\beta=\log N/K$; denote the resulting positive measure by $\mu_N$. Smearing a cell mass within that cell gives the same weak limits. Write $\rho$ for the uniform physical probability measure and $k=9/2$. For any fixed strictly positive continuous stiffness profile $\lambda$ on the physical torus,

$$
 \lim_{N\to\infty}\frac1V\log
 \mathbb E\exp\!\left[-V\int(\lambda-1)\,\mathrm d\mu_N\right]
                  =-k\int\log\lambda\,\mathrm d\rho .                 \tag{1}
$$

In the weak topology on finite positive measures $\mu_N$ has good rate at speed $V$

$$
 I(\mu)=\int\!\left[u-k-k\log(u/k)\right]\mathrm d\rho
                         +\mu_{\rm s}(T^4),
 \qquad \mu=u\rho+\mu_{\rm s},\quad \mu_{\rm s}\perp\rho .           \tag{2}
$$

At $u=0$ the integrand has value $+\infty$. Under the tilt (1) the typical measure is $k\lambda^{-1}\rho$. With no tilt the mean total, typical local density and cost of singular excess energy in (2) use the full original action, including its plaquette filter.

**Frozen box stiffness.** In the disjoint boxes of the [massless pressure proof](native_massless_source_pressure.md), choose $\lambda_Q$ as a value of $\lambda$ in box $Q$. The maximum difference of this step function from $\lambda$ tends to zero by uniform physical continuity and $l/N\to0$. Positivity brackets the true stiffness by the frozen one multiplied by $1\pm o(1)$ since $\lambda$ has a positive minimum. The same Gaussian estimates hold for either of these multipliers. For a simultaneous comparison with homogeneous stiffness choose the Wilson floor constant in every $H_Q$ smaller by the common positive factor $\min(1,\inf\lambda)/\max(1,\sup\lambda)$, decreasing it a further fixed factor if needed for the two brackets. The total spatially weighted action dominates the Wilson floor with weights $\lambda_Q$ by global coercivity. Its retained truncated outputs are weighted by $\lambda_Q$ exactly up to the preceding bracket. Thus the same $H_Q$ give the open-box upper at $x_Q=\beta\lambda_Q$. The lower clamps and radial average work with $\sqrt{x_Q}$ on internal free edges and with $\sqrt{\beta}$ on the inter-box edges. The bounds on $x_Q/\beta$ are uniform in $Q,N$, so the total boundary cost, cubic error and change to $A(z)$ are still $o(V)$ in the exponent. A high $S_g$ incurs at least $\beta(\inf\lambda)S_g$ in the tail. The fieldwise source estimate, low-energy vacuum radial integral and flat matter reference are exactly those of the homogeneous proof. Consequently the ratio of the two original integrals equals the ratio of the Gaussian products up to $e^{o(V)}$. Its logarithm is

$$
       -\frac32\sum_{\substack{Q\\\text{disjoint gauge boxes}}} k_Q\log\lambda_Q
           +o(V)=-kV\int\log\lambda\,\mathrm d\rho+o(V),
$$

since $k_Q=3|Q|+O(l^3)$. This proves (1) for every allowed source family. The same bracket applies if a smooth stiffness multiplies the continuum energy at its physical point within the cell.

**Spatial lower and upper.** Chernoff's inequality gives the local upper with the supremum over continuous $\lambda>0$ of

$$
     \int(1-\lambda)\,\mathrm d\mu+k\int\log\lambda\,\mathrm d\rho .
$$

The scalar exponential moment of the total mass gives exponential tightness, since measures of bounded total mass are weakly compact on the torus. On the absolutely continuous part the pointwise supremum is realized at $\lambda=k/u$ for $u>0$, and on the singular support the supremum sends $\lambda$ to zero. More explicitly first optimize measurable $\lambda$ in $[1/j,j]$ by clipping the pointwise optimum, taking $1/j$ on a $\rho$-null support for $\mu_{\rm s}$. Every such bounded test can be approximated in $L^1(\rho+\mu)$ by continuous functions valued in the same interval and the logarithm there is Lipschitz. The optimized integrands increase to their respective limiting suprema, giving (2), including the infinite cases.

For a strictly positive continuous density $u$, use the tilted law with $\lambda=k/u$. Formula (1) applied to $\lambda$ and $\lambda-sf$, for any fixed continuous test $f$ and small real $s$, gives the derivative at zero equal to $\int f u\,\mathrm d\rho$. Chernoff bounds on either side and finite sets of tests put $u\rho$ in every given weak neighborhood with tilted probability tending to one. Reversing the tilt on that neighborhood, also controlling the single test $1-\lambda$, gives the lower with (2). For any finite-rate $\mu$ convolve the whole measure with a smooth positive approximate identity for $\rho$. The resulting smooth strictly positive densities converge weakly to $\mu$. Their masses equal $\mu(T^4)$. The convolution of $u\rho$ alone has log integral at least $\int\log u\,\mathrm d\rho$ by concavity and translation invariance, and the singular contribution can only increase that integral. Thus these approximants have rate at most $I(\mu)$; the open lower follows. The typical measure under each tilt follows from the same differentiability argument.

**Joint unshifted topology.** Suppose in addition that the row dimension is $o(V/\log N)$ and $h_N\log(1+t M_N^2)=o(V)$ with the cell norm $M_N$ of the [border estimate](massless_finite_source_macroscopic_profile.md). Then $(\beta Q_0/V,\mu_N)$ has joint good rate $I(\mu)$ on $\nu=0$ and infinite rate for $\nu\ne0$. For each fixed Lipschitz physical test $f$ of sup norm at most one the [sharp local index inequality](logarithmic_chiral_projector_flux.md) implies, on $|\int f\,\mathrm dQ_0|\ge uV/\log N$, at least $4uV/\log N-C_{A,f}N^3(1+\log N)^2$ singular energies below $N^{-A}$, for arbitrary fixed $A>0$. The border removes only $h_N$ directions; the Haar and determinant prefactors have log bounded above by $C_KV+o(V)$ against the original vacuum. The log probability divided by $V$ tends to $-\infty$ by taking $A\uparrow\infty$. The zero-field complete coefficient bounds its full partition below by the original vacuum. On bounded action the normalized total variation of $\beta Q_0/V$ is bounded by a constant times the normalized total action, by reconstruction and Wilson coercivity. Exponential tightness of this mass permits passing from the finite Lipschitz tests to the joint weak topology on signed measures, where bounded-variation families are weakly compact. In detail, take arbitrarily large action cutoffs to bound its complementary probability at any desired exponential rate; on each resulting compact set a closed subset away from $\nu=0$ is detected by finitely many such tests. The open lower at $\nu=0$ follows by subtracting their superexponentially small failure probabilities from the marginal open lower for $\mu_N$. This proves the joint rate on the fluctuation scale of the original gauge law.
