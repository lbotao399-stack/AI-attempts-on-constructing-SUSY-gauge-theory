# Rectangular Wilson data distinguish two bare trajectories and define a regular massless chart

Issue #305, C16/B08. Li Botao, operator. OpenAI Codex, calculation. Use the fundamental Wilson trace and the unit physical box of [the rectangle calculation](running_rectangle_coulomb.md). Fix the same lattice rectangles **before choosing the coupling** by taking $R=\lfloor(\log N)^{1/10000}\rfloor$, $T=\lfloor(\log N)^{1/1000}\rfloor$, $N=32\cdot3^j$, $j\ge1$. Under the original massless gauge–Majorana probability use the reading
$$
 \frac{R\log N}{T}\log\frac{\langle W_{R,T}\rangle_\beta}
                                  {\langle W_{2R,T}\rangle_\beta}.
                                                                    \tag{1}
$$
If $\beta/\log N$ belongs to any fixed closed positive interval, (1) minus $3\log N/(8\pi\beta)$ tends uniformly to zero. All estimates (2)–(3) of the rectangle proof are uniform on that interval: the lengths defined here differ by fixed bounded factors from the bounds there, and the per-volume pressure errors at common boxes are uniform for comparable coefficients by [the energy proof](running_energy_law.md). The Fourier integral error in $R G_3(R)$ is independent of the coupling. Both Wilson means are positive throughout the interval at large $N$. The Pfaffian, original thermal seam and gauge collar stay the same across this comparison.

On the original bare Ward family $1\le K_0\le2$, (1) tends to $3K_0/(32\pi)$. On any family with $\beta/\log N\to3/\pi^2$, its limit is $\pi/8$. These limits differ since $3/(16\pi)<\pi/8$. This distinction is measured by actual integrated Wilson loops of the same sizes in both theories. The slope $3/\pi^2$ is selected by the [audited one-loop inverse-coupling subtraction](ward_root_near_physical_coupling.md) if the fixed-physical-scale inverse coupling stays bounded and its matching error divided by $\log N$ tends to zero. Those last two properties have to be proved for a nonperturbative construction.

## A trajectory specified by the integrated observable

Fix arbitrary positive slopes $u<3/\pi^2<v$. Take positive real tolerances $d_N\to0$. There exist a common $0<\xi<1$ and a choice $\beta_N\in(u\log N,v\log N)$ for every sufficiently large $N$ such that (1) equals $\pi/8+\xi d_N$ exactly, its derivative in $\beta$ is nonzero, and the massless Ward determinant $\delta_N(0)$ is nonzero at that coupling. In particular the original physical Ward quotient on this chart is exactly zero at bare gluino mass zero and $\beta_N/\log N\to3/\pi^2$. The tolerances can for example be $e^{-N^2}$.

Indeed, on the interval and an open neighborhood the true massless vacuum is positive, and at sufficiently large $N$ both Wilson means are positive. The undivided integrals are entire functions of $\beta$ by compactness. Thus (1) is real analytic on the interval and nonconstant because its endpoint values eventually bracket a fixed neighborhood of $\pi/8$. Its critical points have isolated zeros of the derivative. Independently, [the Ward nonidentity theorem](ward_mass_compact_residue.md) makes the two undivided factors of the massless denominator nonidentically zero analytic functions of $\beta$ for $6\mid N$. From the interval remove the critical points and the zeros of both factors; they form a countable set. Its image under (1) is countable. Exclude every value of $\xi$ for which $\pi/8+\xi d_N$ hits that image at any of the countably many sufficiently large cutoffs. The intermediate value theorem now gives an interior preimage at every such $N$, each with regular Wilson response and regular Ward chart. The Ward numerator vanishes at zero bare mass by its finite axial identity. Equation (1) uniformly compared to $3\log N/(8\pi\beta)$ forces the stated limit for every selection of the preimages. Similarly any fixed level strictly inside $(3/(8\pi v),3/(8\pi u))$, outside a countable set of levels, is attained exactly on regular massless charts for all sufficiently large $N$. No quantitative cutoff-uniform lower bound for the slope of (1) is used here.

## A calibrated sequence with a nonvanishing response

A second selection supplies actual response conditioning. Write $u=\beta/\log N$, $u_0=3/\pi^2$ and $H_N(u)$ for (1). On a fixed closed neighborhood of $u_0$,
$$
 \left|H_N(u)-\frac{3}{8\pi u}\right|\le C R^{-2}.
$$
To track the error in the Green function, for small $q$ the Taylor formulas for the trigonometric and hyperbolic functions give $|\omega(q)-|q||\le C|q|^3$ and $|1/\sinh\omega(q)-1/|q||\le C|q|$. In the integral for $G_3(l)$ replacing its integrand by $e^{-l|q|}/(2|q|)$ costs at most $C\int_{|q|<c}e^{-c' l|q|}(|q|+l|q|^2)d^2q+C e^{-c''l}\le C/l^3$. Thus $|l G_3(l)-1/(4\pi)|\le C/l^2$. At $l=R,2R$ the other errors from the rectangle proof, after multiplication by $R$, are bounded by $C(R\beta^{-1/125}+R^3/T+RT/\beta)$ plus its explicit spatial Riemann bound times $R$. Each is bounded by $C R^{-2}$ by the chosen exponents. This proves the stated uniform estimate.

On the interval with endpoints $u_0-1/R$ and $u_0+1/R$, the mean value theorem gives an interior point at which the derivative of $H_N$ equals $-3/(8\pi u_0^2)+O(1/R)=-\pi^3/24+O(1/R)$. The finite derivative is continuous. Move the point inside a sufficiently small open neighborhood within that interval to avoid the isolated Ward zeros with derivative change at most $1/R$. On this massless Ward-regular sequence the reading equals $\pi/8+O(1/R)$ and
$$
 \frac{R(\log N)^2}{T}\!
 \left[
 \frac{\langle W_{2R,T}E\rangle}{\langle W_{2R,T}\rangle}
 -\frac{\langle W_{R,T}E\rangle}{\langle W_{R,T}\rangle}
 \right]=-\frac{\pi^3}{24}+O(1/R).
$$
The bracket is the bare Wilson derivative of the log ratio: differentiating the normalized weights in $\beta$ subtracts the same vacuum energy from the two readings, and the residual sign is fixed by the Wilson factor $e^{-\beta E}$. This sequence gives a shrinking reading error and a response bounded away from zero in $u$. The earlier preimages give the prescribed reading tolerance; simultaneous slope conditioning at those particular preimages is unresolved.

## Two-loop bare data

Martin and Vaughn, equations (2.1)–(2.3), give the perturbative gauge coefficients with $S(R)=0$ for the pure vector multiplet. For $SU(2)$ the adjoint Casimir is $C(G)=2$. Thus the coefficients of $-g^3$ and $-g^5$ in the perturbative beta function $dg/d\log\mu$ are respectively $6/(16\pi^2)$ and $24/(16\pi^2)^2$. These are continuum perturbative inputs. [Martin and Vaughn](https://arxiv.org/abs/hep-ph/9311340).

Explicitly, if a physical running inverse coupling $h=1/g^2$ obeys this expansion with a remainder bounded by $C/h^2$ in $dh/d\log\mu$ as $h\to\infty$, its derivative is $3/(4\pi^2)+[48/(16\pi^2)^2]/h+O(h^{-2})$. Integration first gives $h/\log\mu\to 3/(4\pi^2)$ and then $h=(3/(4\pi^2))\log\mu+O(\log\log\mu)$, with $\mu$ measured in fixed physical units. Substituting that bound into $1/h$ leaves an integrable error $O(\log\log\mu/(\log\mu)^2)$ in the derivative with respect to $\log\mu$. With $\mu=N$ this gives
$$
 4h=\frac{3}{\pi^2}\log N+\frac{1}{\pi^2}\log\log N+
          \text{constant}+o(1).
$$
For any prescribed constant, this last expression without the remainder can itself be used as the input bare Wilson coefficient at large $N$ in [the regular Ward perturbation construction](ward_root_near_physical_coupling.md). There is a Ward-regular sequence within $e^{-N^2}$ of that input; it has the proved leading Wilson reading $\pi/8$. The inverse construction from (1) establishes only the leading bare slope. A two-loop error estimate for (1), a nonperturbative matching to a physical running coupling, and a renormalization condition at fixed positive physical distance all remain open.

Signed by OpenAI Codex.
