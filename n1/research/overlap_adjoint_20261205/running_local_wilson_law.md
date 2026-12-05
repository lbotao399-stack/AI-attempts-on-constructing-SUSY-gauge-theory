# Local Wilson loops under the massless overlap measure

Issue #305, adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex, calculation. Fix finitely many closed oriented lattice paths starting at the origin of $\mathbb Z^4$, of fixed lengths as $N=32\cdot3^j$ increases. Let $U_\gamma(x)$ be the ordered link product on the translate of path $\gamma$ to site $x$. Keep the original thermal gauge and fermion measures and $\beta=4\log N/K_0$. Evaluate any bounded Lipschitz function $f$ of the tuple of matrices $\sqrt\beta\,(U_\gamma(x)-1)$ invariant under common $SU(2)$ conjugation. Its site average concentrates exponentially at speed $V=N^4$ around the following Gaussian expectation. This holds under the pure gauge law, the massless overlap vacuum, each sequence of masses $0\le m\le M/N$ with $M$ fixed, and the complete top-source law. In the translation-invariant vacua it gives the limiting law for gauge-invariant readings at a specified site.

For each path take its oriented real edge current $J_\gamma$, with repeated edges counted with sign (reverse steps count at the base of the positive edge). The limiting Lie-algebra matrices are centered Gaussian. In the three real color coordinates with norm $|X|=\|X\|_{\rm op}$ of [the open box calculation](open_box_pressure.md), their components are independent across colors. Within one color the covariance for paths $\gamma,\gamma'$ is
$$
 \frac1{(2\pi)^4}\int_{[-\pi,\pi]^4}
 \frac{\widehat J_\gamma(k)^*\widehat J_{\gamma'}(k)}
      {4\sum_{\mu\ {\rm axes}}\sin^2(k_\mu/2)}\,d^4 k .            \tag{1}
$$
Here the hat is the edgewise Fourier transform with phase $e^{-ik\cdot x}$, star is Hermitian transpose, and the integral is real by $k\mapsto-k$. For a single elementary plaquette the color variance is $1/2$. In particular, at a fixed vacuum site, or a site sampled uniformly and independently under the top probability,
$$
 \beta\,[1-\operatorname{Tr}(U_\square)/2]
 \ \xrightarrow{\rm law}\ \tfrac14\chi^2_3,
 \qquad \lim_{j\to\infty}\beta\langle1-\operatorname{Tr}(U_\square)/2\rangle
 =\tfrac34.                                                        \tag{2}
$$
The law $\chi^2_3$ is the sum of the squares of three independent real unit Gaussians.

## Exponential comparison for the site average

Use the same open boxes, internal rooted tree, Gaussian reference and good-box event as in [the pressure comparison](open_box_pressure.md). In each box keep the translated tuples whose common fixed bounding cube lies wholly in the box. At most $C_\gamma V/L$ sites are discarded, where $L=\lfloor\beta^{1/32}\rfloor$. For any internal path the linearized loop is the oriented sum of the real link logs $X_e$, and the good-box discrepancy from $U_\gamma-1$ in operator norm is at most $C_\gamma d^2$ by expanding the finitely many exponentials, $d=C_0 L\beta^{-2/5}$. Fix a finite filling by oriented lattice squares for each path current inside the bounding cube. Such a filling follows by interchanging adjacent coordinate steps and canceling inverse steps until the closed word is empty. The linearized loop sum is the pairing of this filling with $BX$, the open oriented curl.

Write $S$ for the sum of $f$ over the full torus and $S_G$ for its Gaussian linearization on just the kept sites. For every fixed real $t$, the pure gauge exponential moment satisfies
$$
 \frac1V\log\langle e^{t S}\rangle_1
 \le \frac1V\log\mathbb E_G e^{tS_G}+o(1).                         \tag{3}
$$
Indeed, the deleted sites cost at most $|t|\|f\|_\infty C_\gamma V/L$ in the exponent. Drop the crossing weights, all bounded by one after the common scalar removal. On each good box the Wilson and Haar log comparison costs $C L^4(\beta d^3+d^2)$ and the tilt costs at most $C_{f,\gamma}|t|L^4\sqrt\beta d^2$ beyond its Gaussian counterpart. All three costs divided by $L^4$ tend to zero. The bad tilted box integral is at most $\exp[-\beta^{1/5}/2+C|t|\|f\|_\infty L^4]$. Its Gaussian tilted reference is at least $G\exp[-C|t|\|f\|_\infty L^4]$, with $\log G\ge-CL^4(1+\log\beta)$. Thus the relative bad contribution per box is at most $\exp[-\beta^{1/5}/4]$ eventually. The two sides of the unperturbed comparison bound the denominator below by the Gaussian product times $\exp[-CV\beta^{-1/40}]$. These estimates prove (3).

In each color, $\sqrt\beta B X$ is standard real Gaussian projected orthogonally onto the open curl range. Extend it by zero in the crossing face coordinates. The map from the joint projected face vectors to all kept loop sums has Euclidean operator norm bounded independently of $N$: each is a translate of a fixed finitely supported filling, and each face occurs in boundedly many such sums. Thus $S_G$ as a function of independent standard normals has Lipschitz constant at most $C_{f,\gamma}\sqrt V$. The Gaussian concentration inequality gives
$$
 \log\mathbb E_G e^{t(S_G-\mathbb E_G S_G)}\le C_{f,\gamma}t^2 V .
$$

To compute the limiting Gaussian mean, let $P$ be the orthogonal projection onto the periodic curl range in all face coordinates, and $P_{\rm box}$ onto the open range extended by zero. Deleting the $q\le CV/L$ crossing faces projects the periodic range onto the open range. Restriction commutes with internal curl and any internal edge field extends periodically by assigning zero on the crossing edges. Tree fixing leaves the curl range unchanged by subtraction of an internal gradient. The common subspace of periodic curls vanishing on the deleted faces has codimension at most $q$ in the periodic range, and at most $q$ in the open range. Hence $\operatorname{rank}(P-P_{\rm box})\le2q$ and $\|P-P_{\rm box}\|_{\rm HS}^2\le2q$, since the difference of orthogonal projections has norm at most one. Apply both to the same unit Gaussian for each color. The expected squared difference of face vectors is at most $6q$ over the three colors. Cauchy–Schwarz, the fixed filling norm bound and the deleted site count change $\mathbb E_G S_G/V$ by at most $C_{f,\gamma}/\sqrt L$ relative to the periodic single-site mean.

At nonzero periodic momentum the curl maps a four-component edge field $v$ to $d_\mu v_\nu-d_\nu v_\mu$, with $d_\mu=e^{ik_\mu}-1$. Its edge Gram matrix is $|d|^2 1-dd^*$. Thus the curl-range projection is the curl times its adjoint divided by $|d|^2$. At zero momentum the projection vanishes. Pairing with the fillings gives exactly the discrete Fourier sum in (1): their curl-adjoints are the closed currents. The quotient is bounded near zero since the total displacement of each path is zero, hence $\widehat J_\gamma(0)=0$. The discrete sums converge to (1). For a plaquette in axes $\mu,\nu$ its numerator is $|d_\mu|^2+|d_\nu|^2$, yielding $1/2$ by permutation of the four axes.

Combining (3) with the two Gaussian comparisons and exponential Markov, every fixed deviation $\epsilon>0$ from the limiting Gaussian mean has pure-gauge probability bounded by $e^{-c_\epsilon V}$ at sufficiently large $N$ (use opposite small fixed $t$ for the two tails; a constant $f$ is immediate). On the energy shell, equation (4) of [the relative pressure proof](massless_relative_pressure.md) bounds every original density above by $p(1)\exp(C_M V\beta^{-1/40})$. Its partition relative to pure gauge is at least $p(1)\exp(-C_M V\beta^{-1/40})$. Outside the shell the same proof makes the normalized probability exponentially small. This transfers the concentration to every asserted measure with a possibly smaller positive exponent. The massless and massive vacuum laws are translation invariant. Moving the antiperiodic seam conjugates the fine operator by the scalar site sign; the Pfaffian is unchanged since the complete site dimension is twelve. Thus their one-site expectations equal those at a uniformly sampled site. For the top insertion the statement uses that sampled site.

## The unbounded Wilson observable

For each of the six positive elementary orientations,
$\beta(1-\operatorname{Tr}U_\square/2)=\|\sqrt\beta(U_\square-1)\|_{\rm op}^2/2$. Bounded truncations and the local law give its liminf in mean at least $3/4$. The sum of all six means at a uniformly sampled site tends to $9/2$ by [the energy law](running_energy_law.md). Thus every mean tends to $3/4$, proving (2). Convergence in distribution and convergence of these nonnegative first moments also give uniform integrability, by bounded truncation.

For any fixed filled loop its squared chord is bounded by a fixed multiple of the sum of the squared plaquette chords in a group-word filling: interchange successive steps, telescope products of unitary matrices, and use Cauchy–Schwarz. The filling uses finitely many translates, allowing repetitions. Uniform sampling preserves the marginal plaquette distribution at every offset, also under the top law. Hence the scaled Wilson deficit of every such loop is uniformly integrable. In the expectation for any fixed loop with normalized Wilson trace $\operatorname{Tr}(U_\gamma)/2$, the limiting coefficient is **three halves times its diagonal covariance (1)**. This is a microscopic result for each fixed lattice path. The normalization of a terminal gluino insertion at fixed physical resolution remains open.

Signed by OpenAI Codex.
