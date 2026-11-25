# Simultaneous optimal charge-one activation of the original separated site masses

On the fixed physical four-torus take either native action and any two fixed profiles $f,h$ of the [original separated site masses](../../../../chiral_pair.md). At $g_N^2N^6\log N\to0$ the actual periodic massless expectation satisfies, for all sufficiently large $3\mid N$,
$$
 8\pi^2+c/N^2\le -g_N^2\log\langle O_a(f)O_a(h)\rangle_{g_N,0}
                      \le 8\pi^2+C_{f,h}/N^2 .
$$
Under the probability normalized by this strictly positive insertion the physical half-energy radius of the original gluino connection lies between fixed positive multiples of $\ell/\sqrt N$ with probability tending to one. Both centered energy profiles converge in probability in $L^1(\mathbb R^4)$ to $48/(1+|y|^2)^4$. The action cost and radius bounds concern the simultaneous cold trajectory.

**Uniform chart bounds on the trial.** Take the [noncommuting exterior trial](massless_charge_one_optimal_trial.md), rescaling the physical side to one, with $a=1/N$ and $r=K\sqrt a$ for a constant $K\ge1$ to be chosen from the profiles. Its exterior constant connection has strength $r$. The previous wrong-duality estimate and [quadratic jet calculation](charge_one_optimal_lattice_scale.md) give $X\le C[r^4+(a/r)^4]\le C_K/N^2$. The argument for the original positive Weyl gap gives a bound $c r$ for fixed $K$: its polar error is still bounded by $C a r^2(1+r^{-3/4})$ outside the testing ball. The same gap with a smaller constant holds on the rooted Haar cube of radius $N^{-8}$ per free link.

On a fixed finite physical atlas, with central regular frame and exterior singular frames of the true bundle, the unshifted native potentials on this whole cube satisfy
$$
             |A_N|\le C/r,\qquad |\partial A_N|\le C/r^2,            \tag{1}
$$
with $C$ independent of $K\ge1$ once $r$ is small. For the true connection the regular BPST formula gives these bounds on the central chart. There the exterior constant is conjugated by the standard unit radial clutching map with $j$th derivatives $C_j d^{-j}$ at distance $d$; its multiplier $h(d/r)$ vanishes for $d<r$. The fixed exterior instanton cutoff is away from the center, where all transitions have bounded derivatives. On the other fixed charts there is positive distance from the center. Globally $|F|\le C/r^2$ and $|\nabla F|\le C/r^3$. To pass (1) to the sampled connection, in a true radial gauge on each patch of radius $C_0a$ the scaled potentials and their first two unit-coordinate derivatives are bounded by $C a^2/r^2$. This follows by differentiating the radial curvature integral with $|\nabla^j F|\le C_j r^{-2-j}$, $j\le2$, and $a\le r$. The same bounds hold for the deviations of the straight-transport column from its zero-link column through two unit-coordinate derivatives, by differentiating the transport equation on bounded unit segments. For the discrete short paths only their fixed link matrices differ from identity, by at most $C a^2/r^2$. The contour resolvent and polar normalization of the [sampling comparison](../../../../charge_one_background.md) preserve these differences through two unit-coordinate derivatives, including the fixed smooth weights. The resulting physical connection difference and its first derivative in the radial gauges are bounded by $Ca/r^2$ and $C/r^2$. When changing to the fixed true charts the derivative of the difference tensor incurs at most $C(a/r^2)(1/r)$ since the transition derivative is controlled by both true gauge potentials. The native link cube perturbation changes the connection and its derivative by at most $C a^{-1}N^{-8}$ and $C a^{-2}N^{-8}$ in matched bundle frames, by the same twice-differentiated contour formulas about its center. The fixed-chart changes respect (1). Bundle identifications here intertwine the original spin and adjoint structures.

**Mass in a physical ball.** For any fixed open physical ball $B$ there exists $C_B$ independent of $K$ such that on this cube every unit original Dirac zero mode satisfies
$$
                       \|u\|_{L^2(B)}\ge e^{-C_B/r^2}.                \tag{2}
$$
Here is a local proof of the quantitative continuation used in (2). The flat spin symbol squares to the scalar Laplacian. On each fixed chart Dirac's equation and (1) thus give the vector inequality $|\Delta u|\le C(r^{-1}|\partial u|+r^{-2}|u|)$. Take a fixed small physical $b>0$ such that each test ball of radius $6b$ lies in one chart of our fixed cover and the given observation ball contains a $b$-ball. Constants in the argument may depend on $b$. On the annulus $b/4<|x|<4b$ about a chart center, put $t=\log|x|$, $\phi(t)=e^{-t}$. For a smooth compactly supported chart component $v$ set $z=e^{\tau\phi+t}v$; all unweighted norm conversions on this fixed annulus are bounded by constants depending on $b$. The conjugate of the scalar Laplacian times its radial factors is $S+A$ in $L^2(\mathrm dt\,\mathrm d\omega)$, with
$$
 S=\partial_t^2+\Delta_{S^3}-1+\tau^2(\phi')^2,\qquad
 A=-2\tau\phi'\partial_t-\tau\phi''.
$$
The unweighted quadratic commutator term equals
$$
 2\operatorname{Re}\langle Sz,Az\rangle
 =4\tau\int\phi''|\partial_t z|^2+
  \int[4\tau^3(\phi')^2\phi''-\tau\phi'''']|z|^2 .
$$
Both $|\phi'|$ and $\phi''$ have a positive lower bound on the annulus. Also $\tau\|\mathrm d_{S^3}z\|_2^2\le \tau\|Sz\|_2\|z\|_2+C\tau^3\|z\|_2^2$ by integration by parts. Cauchy–Schwarz and $\|(S+A)z\|^2=\|Sz\|^2+\|Az\|^2+2\operatorname{Re}\langle Sz,Az\rangle$ therefore give
$$
 \tau^3\|e^{\tau\phi}v\|_2^2+\tau\|e^{\tau\phi}\partial v\|_2^2
                 \le C_b\|e^{\tau\phi}\Delta v\|_2^2
$$
for all sufficiently large $\tau$. Summing the scalar inequalities works componentwise. For $v=\eta u$, let $\eta$ vanish up to $b/4$, equal one from $b/2$ to $3b$ and vanish from $4b$ outward. When $\tau\ge C_b/r^2$ both lower-order terms of the vector inequality are absorbed on the left. The cutoff derivatives are supported in the two transition annuli. Integrating the component equation by parts with a cutoff around either annulus and absorbing the first-derivative terms gives the Caccioppoli bound $\|\partial u\|_{L^2(\mathrm{annulus})}\le C_b(1+r^{-1})\|u\|_{L^2(\mathrm{enlargement})}$, with the inner enlargement contained in the $b$-ball. Consequently, since the weight decreases strictly with radius, there exist $C_b,c_b>0$ with
$$
 \|u\|_{L^2(B_{2b})}\le e^{C_b\tau}\|u\|_{L^2(B_b)}+e^{-c_b\tau}\|u\|_2
                      \qquad (\tau\ge C_b/r^2).
$$
For the outer cutoff the strictly positive weight difference is $\phi(\log(2b))-\phi(\log(3b))$ and absorbs the polynomial prefactors. A finite cover by $b$-balls supplies one with mass at least a fixed fraction of the global unit norm. Join its center to the observation ball center by a chain of uniformly bounded length, with successive centers at distance at most $b$. If the previous $b$-ball has norm at least $e^{-D/r^2}$, choose $\tau=C'_b(1+D)/r^2$ large enough that the outer error is less than half this bound. The inequality gives $e^{-D'/r^2}$ as a lower bound in the next $b$-ball. This proves (2) in finitely many steps, uniformly in all choices of unit zero mode.

**Detection by the actual site averages.** On the region where $f$ is bounded below by $\epsilon_f>0$, choose a fixed center and concentric balls of radii from $b$ up to $2b$, still strictly inside this region. In physical Hilbert norms the blocked gap from the [original covariance](../../../../fermion_refinement.md) gives for every test spinor $v$
$$
             \|v\|_2\le C\,[a\|\not D^{\rm phys}v\|_2+\|Bv\|_2].
$$
Indeed in unit-cell units use $v=L^{-1}(\not D+2B^\dagger B)v$, $\|L^{-1}\|\le C$, $\|B\|\le1$. Use for $v$ a zero mode multiplied by a cutoff equal to one in $B_d$ and zero outside $B_{d+La}$ with gradient at most $C/(La)$, where $L$ will be a fixed large constant. Commuting the cutoff through $B$ costs at most $C/L$ times the $L^2$ norm of the spinor within $B_{d+(L+C_0)a}$: its site and continuum values at any coupled pair differ by at most $C/L$ since their distance is at most $C_0 a$, and the absolute scalar averaging kernel has bounded operator norm by the Schur test or finite overlap of its fixed unit-cell weights. Increase $C_0$ to allow the full support at each contributing site. The Dirac product rule gives the same bound for the derivative term. Every remaining site cutoff coefficient is supported where $f\ge\epsilon_f$ provided the expanded ball lies in $B_{2b}$. Thus, with $G_f$ the original kernel Gram, a unit zero mode obeys
$$
 \|u\|_{L^2(B_d)}\le C_f\langle u,G_f u\rangle^{1/2}
       +\frac{C}{L}\|u\|_{L^2(B_{d+(L+C_0)a})} .
$$
Fix $L$ so $2C/L\le1/2$. Among consecutive layers of thickness $(L+C_0)a$ between $b$ and $2b$ there is at least one whose outer norm is at most twice its inner norm. Otherwise (2) and iteration would give $1\ge2^{\lfloor b/((L+C_0)a)\rfloor}e^{-C_b/r^2}$, impossible for large $N$ if $K$ is fixed large enough since $r^2=K^2a$. At that layer the Gram satisfies $\langle u,G_f u\rangle^{1/2}\ge c_f e^{-C_b/r^2}$ by monotonicity of the interior masses. Select the same $K$ large enough also for a ball within $h>0$. This lower bound holds for every unit zero mode on the entire Haar cube; the chosen annulus can depend on the spinor. In particular both site Grams are bounded below by $e^{-C_{f,h}N}I$ there for large $N$.

**Integration.** The cube has four obligatory negative modes and a complement gap at least $c r$ in physical units. Its actual mixed quaternionic coefficient $u y+v x$ is at least $e^{-C N}$ by the two Gram bounds. The [scalar endpoint calculation](massless_charge_one_optimal_trial.md) therefore applies to this same cube, with its lower integrand now at least $a^2 e^{-C(V+N)}$ before the Boltzmann factor. The Haar loss remains $C V\log N$, $V=N^4$. The universal upper bound on the coefficient is $C a^2e^{CV}$, and the deterministic action excess is at least $c/N^2$. Vacuum division has error $o(N^{-2})$ by the stated coupling hypothesis. These bounds prove the activation estimates and give $\limsup N^2g_N^2\log\mathbb P\{X\ge(C_{f,h}+t)/N^2\}\le-t$ for $t>0$, using the constant of the trial upper bound. Apply the [physical radius](charge_one_optimal_lattice_scale.md) and [BPST density](physical_bpst_weyl_limit.md) theorems on such sublevels to conclude.
