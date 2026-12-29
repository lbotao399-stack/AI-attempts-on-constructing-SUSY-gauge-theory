# A two-charge measurement of the vacuum angle dependence

Use the [common regulator](README.md#common-input) with all periods trivial. The vacuum remains at angle zero. Varying the angle here means inserting the characteristic function of the integer charge $q=\nu/4$. The response includes coincident terms automatically. No integration of a separated-point Ward identity through its contact singularities is used.

## 1. The first shape coefficient beyond susceptibility

Let $Z_k(m)$ be the integral at fixed **signed** charge $k$ and zero angle. Reflection interchanges the signs. For $k\ge0$ write $R_k=[m^{2k}]Z_k(m)$, and set $S=[m^2]Z_0(m)$ and $T=[m^4]Z_1(m)$. Here $Z_0(m)$ denotes charge zero, while $Z(m,\theta)$ sums all charges. In particular $R_0=Z(0,0)>0$. Every $R_k$ integrates the positive nonzero-mode product on fields with precisely $4k$ zero slots and charge $k$. Extra kernels go into higher powers. This is the reduced integral used in [the sector sampling work](../massless_reduced_sector_sampler.md).

For $V$ lattice sites define the response per site by $f(\theta)=-V^{-1}\log[Z(m,\theta)/Z(m,0)]$ near zero angle. Write $\chi=f''(0)$ and $b_2=f^{(4)}(0)/(12\chi)$ when $\chi>0$. The dimensionless ratio of interest is

$$
\mathcal R=\frac{2R_0 R_2}{R_1^2}.
$$

**Claim.** At fixed cutoff with $R_1>0$ the massless singularity of $b_2$ is removable and

$$
\begin{aligned}
[m^2]\,Vf &= \frac{2R_1}{R_0}(1-\cos\theta),\\
[m^4]\,Vf &=
\left(\frac{2T}{R_0}-\frac{2S R_1}{R_0^2}\right)(1-\cos\theta)
+\frac{R_1^2}{R_0^2}(\mathcal R-1)(1-\cos 2\theta),\\
b_2(0^+)&=-\frac1{12},\qquad
[m^2]\, b_2=\frac{R_1}{2R_0}(1-\mathcal R).
\end{aligned}
$$

In particular $V\chi$ has quadratic coefficient $2R_1/R_0$ and the dimensionless slope ratio $4[m^2] b_2/[m^2](V\chi)=1-\mathcal R$. The common bare-to-physical *linear* mass factor cancels. No continuum extrapolation is implicit.

**Proof.** At order $m^2$, $Z$ has coefficient $S+2R_1\cos\theta$. At order $m^4$ the coefficient is $[m^4]Z_0(m)+2T\cos\theta+2R_2\cos 2\theta$. Higher charges cannot enter. Divide by $R_0$ and take the logarithm. The fourth-order term subtracts half the square of the quadratic term. Use $2\cos^2\theta=1+\cos2\theta$ and subtract the result from its value at zero. This gives the first two formulas. If the coefficients of $1-\cos\theta$ and $1-\cos2\theta$ through this order are $a$ and $b$, the second and fourth derivatives of this polynomial are $a+4b$ and $-a-16b$. Dividing after cancellation of $m^2$ gives the last formula. The neutral term $S$ and the unit-charge correction $T$ cancel from that slope. All series are local Taylor series of finite integrals with nonzero constant denominator. The leading small-mass charge law is already studied in [small_mass_index_law.md](../small_mass_index_law.md).

## 2. Why the charged leading coefficients are present

For each **fixed** positive integer $k$, $R_k>0$ on sufficiently fine equal even tori, using the fixed-smooth index and compactness inputs below. The onset can depend on $k$. Here is the extension of the [unit-charge construction](../thermal_charge_one.md) to the present spin and arbitrary fixed $k$.

Choose $k$ disjoint coordinate balls away from one open spatial cube times the time circle. On each use the clutched degree-one connection of the same duality with the same small scale $\rho$, cut off on a fixed annulus as in the unit-charge proof. Outside the balls take the trivial connection. The clutching degrees add, and the disjoint cutoffs bound the wrong-duality curvature by $C_k\rho^2$ in supremum norm. The cylinder has volume $s>0$ in the unit torus. There the temporal antiperiodic inequality has constant $1/\pi$. The norm of a spinor is periodic in **all** directions even with four spin signs. Scalar Poincaré and $|d|v||\le|\nabla_A v|$ bound its fluctuation from its mean by $\|\nabla_A v\|_2/(2\pi)$. Comparing the mean on the cylinder gives

$$
\|v\|_2\le \frac{1+3/\sqrt s}{2\pi}\|\nabla_A v\|_2 .
$$

The Dirac square on the chirality seeing the small curvature therefore dominates half the covariant gradient square when $\rho$ is sufficiently small. The other chirality has precisely $4k$ zero modes by the adjoint index, since the degree-four Chern character is $-4c_2$. Choose the orientation giving positive index.

Keep this smooth connection fixed. The [smooth index comparison](../smooth_index_bridge.md) applies with the four flat spin holonomies, which leave plaquettes unchanged. The [smooth singular-value compactness argument](../smooth_thermal_singular_values.md) applies in local frames with the four signs as detailed in [the flux anchors, section 2](../../overlap_d11_nonexact_center_flux_20261226/anchors.md). Indeed $4k+1$ orthonormal slots of singular value $o(1/N)$ would have orthonormal strong limits by the local rescaled difference bound. Testing against smooth sections would put all in the continuum kernel. This contradicts its dimension. The index supplies at least $4k$ exact zeros, so the next slot stays positive at each sufficiently fine cutoff. On an open link neighborhood the index is constant, the next slot stays positive and every gauge factor is strictly positive. Haar integration proves the claim. This supplies no lower bound uniform in the cutoff.

## 3. A measurement at any positive mass

At fixed reference mass $\mu>0$, draw gauge fields from the **full** positive Majorana law at angle zero. The mass polynomial on each field is a product of nonnegative factors. Mark each nonreal quartet with squared singular value $u$ independently with probability

$$
\frac{(1-u)\mu^2}{u+(1-u)\mu^2}.
$$

Count the mass power $J$ as two per mark plus the forced power $\dim_{\mathbb C}\ker D/2$. A unit eigenvalue adds nothing. Equivalently the conditional probability of $J=j$ is $\mu^j[m^j]p_m(U)/p_\mu(U)$ for the original Pfaffian $p_m$. This is the full-count version of the marking in [mesoscopic_mass_sector_odds.md](../mesoscopic_mass_sector_odds.md). The latter leaves hard marks unrestricted to control a different sampling cost.

Let $P_k$ be the **joint** probability of $|q|=k$ and $J=2k$ for $k=0,1,2$. Multiplication by the sampling density cancels $p_\mu$ exactly, giving

$$
P_0=\frac{R_0}{Z(\mu,0)},\qquad
P_1=\frac{2\mu^2R_1}{Z(\mu,0)},\qquad
P_2=\frac{2\mu^4R_2}{Z(\mu,0)},\qquad
\boxed{\mathcal R=\frac{4P_0P_2}{P_1^2}}.
$$

The factor four uses **both** signs in the two nonzero bins. The reference mass cancels. One can integrate the auxiliary marks out on each field. Give its charge bin zero if both chiralities have zeros. Otherwise give it $\prod_u u/(u+(1-u)\mu^2)$ over nonreal quartets. These conditional weights lie in $[0,1]$ and have the same means. Ignoring the minimal-power requirement at finite mass generally changes the result.

For independent samples the optional confidence interval in `theta.py` uses the fact that each sample mean has variance at most $1/(4N_{\rm samples})$. At failure probability $\alpha$ each of the three errors is at most $\sqrt{3/(4\alpha N_{\rm samples})}$ simultaneously except on an event of probability at most $\alpha$, by Chebyshev and a union bound. Clip to $[0,1]$ and use monotonicity of the ratio. A denominator interval reaching zero gives no finite upper bound. No independence between bins is required. Plugging sample means into a ratio can introduce bias. This interval does not account for Markov autocorrelation, a wrong gauge law, or errors in numerical index determination. Minimal events can be exponentially rare.

For the unmarked comparison in `finite_mass`, let $G=Z(1,0)$ and $0<m\le1$. Nonnegative coefficients give $0\le Z_k(m)/m^{2k}-R_k\le m^2G$. The interval uses this inequality separately in the three signed bins. It is a deterministic truncation bound when the supplied table is exact.

## 4. What would discriminate the physics?

Here are two test laws with unfixed positive scales $c,d$. The second sums two equal-weight branches exchanged by a $2\pi$ shift, as motivated by the softly broken theory in [Yonekura, section 3](https://arxiv.org/abs/1405.0734). The finite-volume sum is an ansatz. Neither law is used above.

| Test law up to a common angle-independent factor | $R_1/R_0$ | $R_2/R_0$ | $\mathcal R$ |
|---|---:|---:|---:|
| Independent signed unit-charge events, $\exp(c m^2\cos\theta)$ | $c/2$ | $c^2/8$ | $1$ |
| Two branches, $\cosh(d m\cos(\theta/2))$ | $d^2/8$ | $d^4/384$ | $1/3$ |

Both have $b_2(0^+)=-1/12$. Their leading susceptibility can be matched by $c=d^2/4$. The second harmonic distinguishes them even after that match. For the second law alone, direct differentiation gives $b_2=-1/48-dm/(8\sinh(2dm))$, which also illustrates the danger of interchanging small mass and large volume if $d$ grows with volume.

More generally the highest Fourier harmonic at each power gives $k!R_k R_0^{k-1}/R_1^k=1$ for independent events and $2^k k!/(2k)!$ for two branches. Expand the exponential and hyperbolic cosine, then take only the highest power of $e^{i\theta}$ at order $m^{2k}$. A common analytic angle-independent factor nonzero at zero mass cancels because no lower power reaches this harmonic. The tests compare the first eight orders symbolically.

A value at one volume does not identify the vacuum. The next calculation is to control the three marked probabilities at several cutoffs and physical sides, or bound the corresponding reduced integrals directly. One needs the cutoff limit at fixed physical side followed by growing sides, with control of the small-mass expansion for the regime being interpreted. No numerical vacuum ratio, axion mass or infinite-volume spontaneous symmetry breaking is claimed.
