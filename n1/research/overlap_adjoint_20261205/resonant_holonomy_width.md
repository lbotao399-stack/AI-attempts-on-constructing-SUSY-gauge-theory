# How much temporal holonomy averaging restores the physical source bound?

Issue #305, C14. Li Botao, operator. OpenAI Codex, calculation. Use the [one-link thermal fiber](resonant_sparse_links.md), including its $N$, $\beta$, original vacuum $p$, terminal source $T_b$, eight-dimensional projection $E$, and reference densities $p_\#,T_*$. The marked link is spatial, in direction 1 at the origin. In addition to integrating this full fundamental link, vary the common temporal links as $\exp[i(\pi+\alpha)\sigma_3/(2N)]$ with $-w\le\alpha\le w$. All integrations below are the indicated partial integrations of the original Haar density, with the physical gauge factors.

Uniformly for $0<w\le w_0$ with $w_0>0$ a sufficiently small fixed number, and $N,\beta\to\infty$,
$$
 \frac{c}{w^4+N^{-12}\beta^{-2}}
 \ \le\ \frac{\int T_b\,d\mu}{\int p\,d\mu}
 \ \le\ \frac{C}{w^4+N^{-12}\beta^{-2}}.                            \tag{1}
$$
Thus allowing a fixed positive interval of this one physical holonomy gives a cutoff-uniform ratio on the same resonant family. For every sequence $w\to0$ the exact interpolation is
$$
 \lim\frac{p_\#}{T_*}
 \left(\frac{w^4}{80}+\frac{w^2}{36 N^6\beta}
                      +\frac{1}{12N^{12}\beta^2}\right)
 \frac{\int T_b\,d\mu}{\int p\,d\mu}=1.                              \tag{2}
$$
In particular the two sources of lifting compete at width $w=N^{-3}\beta^{-1/2}$. The same bounds and limit hold with the small transverse-link neighborhoods specified below on the logarithmic running trajectory.

### The conditional measure

Use an unmarked temporal anchor in the chart $\exp(v_\perp)\exp[i(\pi+\alpha)\sigma_3/(2N)]$, with $v_\perp$ in the two Lie algebra directions perpendicular to $i\sigma_3$. In right-translated tangent frames all three chart derivatives have Gram matrix independent of $\alpha$: the derivative in $\alpha$ is the conjugate by $\exp(v_\perp)$ of $i\sigma_3/(2N)$. The Jacobian is nonzero near $v_\perp=0$. On the indicated interval the phase of the first diagonal entry recovers the angle uniquely. At every other link use its left multiplier relative to the commuting flat field at this $\alpha$. Conditional on the anchor these are ordinary Haar translations, so the product Jacobian is triangular. Freeze the unmarked multipliers at identity and $v_\perp=0$. At fixed $\alpha$ the six changed plaquettes are conjugate to the spatial link $g$ or its inverse. Thus after restricting the anchor angle to its strip, the normalized gauge-only measure factors into uniform $d\alpha/(2w)$ times the one-link radial law in [the Haar calculation](resonant_one_link_integral_review.md). This disintegration varies one collective holonomy and one original link.

### The flat complement and its response

Let $D_\alpha$ be the commuting flat overlap at detuning $\alpha$. The same eight Fourier slots $E$ reduce it. Define $D_{\#,\alpha}=N^{-1}E+D_\alpha(1-E)$ and $B_\alpha=|D_{\#,\alpha}|^{-1/2}$. The complementary singular gap $c/N$ and the uniform site bounds for $B_\alpha$ used in (2) of the one-link proof hold throughout this strip, by the shifted flat grid. Write $p_\#(\alpha)=|\det D_{\#,\alpha}|^{1/2}$. The [Fourier derivative estimate](resonant_holonomy_spectral_review.md) gives
$$
 \left|\log\frac{p_\#(\alpha)}{p_\#}\right|\le C\alpha^2 .
$$
It removes the two soft momenta before differentiating the log product. The integral of the second momentum derivative of the log free singular value vanishes by periodicity and the integrable boundary term at zero. The shifted-grid error in its average is at most $C/N^2$ by the dyadic Fourier bound. The two holonomy derivatives each contribute $1/N$; evenness cancels the linear term.

For the actual flat projection $P_\alpha$, $\|P_\alpha-P_0\|\le C|\alpha|$ by telescoping the transports along a cell path of length at most $4b$. Write $J_\alpha=D_{\#,\alpha}^{-1}(D_\alpha+tP_\alpha)$. The difference $J_\alpha-J_0$ has trace norm at most $C_r|\alpha|$. Indeed the difference in $D_{\#,\alpha}^{-1}D_\alpha$ is supported on $E$ and there has norm at most $C|\alpha|$. Also $\|D_{\#,\alpha}^{-1}\|\le CN$ and $\|D_\alpha-D_0\|\le C|\alpha|/N$ by the Wilson contour, so the two inverse factors in the resolvent difference cost $CN|\alpha|$ before multiplying by $t$. The terms involving the physical projections have rank at most $2r$. At zero, $J_0$ acts by $Nt$ on $E$; on $E^\perp$ use the matrix inversion lemma and accretivity of $P_0D_0^{-1}P_0$ restricted to the complement. This gives $\|J_0^{-1}\|\le C_r$. The determinant comparison proves uniform continuity of the flat source at zero with $|T_b(U_\alpha)/T_*-1|\le C_r|\alpha|$ for small $|\alpha|$.

For matrices compared after congruence by $B_\alpha$, the inverse of the flat lifted reference is also uniformly bounded. First keep $P_0$ in the lift. On $E$ its real part is then at least $Nt$, and on $E^\perp$ it is a unitary with nonnegative Hermitian part plus a positive matrix of bounded norm, as in the one-link proof. Restoring $P_\alpha-P_0$ costs at most $CtN|\alpha|$ in operator norm. Thus the original tilted source at the varied spatial link satisfies $T_b(g,\alpha)/T_*=1+O_r(|\alpha|+\theta)$ when both are small, and is bounded above by $C_r$ on the full support. Here $\theta$ is the eigenangle of $g$, and the displayed error means an absolute difference from one bounded by $C_r(|\alpha|+\theta)$. The latter two claims follow from the marked trace bound for the one-link change, including the varying averaging paths.

### Two perpendicular Clifford matrices

On $E$ the free symbol has charged momenta $\pm\alpha/N$ in the temporal direction. Expanding the original half-normalized symbol gives $N D_\alpha|_E=i\gamma_4\operatorname{diag}(1,-1)\alpha/2$ with error norm at most $C\alpha^2/N$. The spatial link contributes (3) of the [resonant derivative](resonant_sparse_links.md). The change in its linear coefficient on replacing the background by $D_\alpha$ costs at most $C N^{-3}\theta |\alpha|/N$. On $E$ each exterior Wilson resolvent, including chirality, stays in the same flat Fourier slots and varies by at most $C|\alpha|/N$ there. The marked link variation has compression $C\theta/N^4$ between those slots, and $B_\alpha$ supplies $N$. The quadratic Wilson remainder and the Schur correction from the complement each cost at most $CN^{-3}\theta^2$. All bounds are uniform for small $\theta$, since the complementary rescaled flat matrix is unitary and its trace-norm perturbation is at most $C\theta$.

The eight singular values of the resulting soft Schur matrix therefore differ from
$$
 u=\left(\alpha^2/4+N^{-6}\theta^2 n_3^2\right)^{1/2}
$$
by at most $C[\alpha^2/N+N^{-4}\theta|\alpha|+N^{-3}\theta^2]$. Here $n_3$ is the third component of the unit color axis of $g$. The two linear terms anticommute in spin because the marked link is spatial. The complement determinant modulus after rescaling is between $\exp(-C\theta)$ and $\exp(C\theta)$.

For any supported link, the vacuum obeys $p(g,\alpha)/p_\#(\alpha)\le C(|\alpha|+N^{-3})^4$. To see this, multiply the eight rescaled rows and columns on $E$ by $(|\alpha|+N^{-3})^{-1/2}$. The resulting soft and mixed blocks are bounded by (2) of the one-link calculation and the flat soft bound. The complement is a unitary plus a perturbation of bounded trace norm. Undoing the two scalings yields the stated fourth power. This pays for the fixed large-angle tail in the gauge integral.

For (1), the small-angle upper bound on the vacuum uses $(|\alpha|+N^{-3}\theta)^4$. For the lower bound restrict to $|n_3|\ge1/2$ and $1\le\sqrt{\beta}\theta\le2$. This has probability bounded below. On it the soft singular values are at least $c(|\alpha|+N^{-3}\theta)$ at large cutoff. The integrated vacuum in $p_\#$ units is thus between fixed positive multiples of $w^4+N^{-12}\beta^{-2}$, and the integrated top in $T_*$ units is between fixed positive constants.

For (2), set $h=w+N^{-3}/\sqrt\beta$. Under the independent angular laws, the fourth-moment norm of $u$ is at most $Ch$ and is bounded below by $ch$. The fourth-moment norm of the soft error on the small-angle event is at most $C[w^2/N+N^{-4}w/\sqrt\beta+N^{-3}/\beta]=o(h)$. Bounding the product of the eight square roots between $(u-\mathrm{error})_+^4$ and $(u+\mathrm{error})^4$ gives an $o(h^4)$ error after integration by Hölder. The higher Gaussian moments, the complement estimate and $p_\#(\alpha)/p_\#\to1$ absorb the remaining factors with the same relative error. On the fixed large-angle tail use the preceding bound and the exponential radial tail; $(w+N^{-3})^4/h^4\le C\beta^2$. Hence the vacuum reading in $p_\#$ units is $\mathbb E u^4+o(h^4)$. Uniform averaging gives $\mathbb E\alpha^2=w^2/3$, $\mathbb E\alpha^4=w^4/5$; the radial law gives $\beta\mathbb E(\theta n_3)^2\to1/6$ and $\beta^2\mathbb E(\theta n_3)^4\to1/12$. Substitution gives the three coefficients in (2). The rotated top reading in $T_*$ units tends to one.

### Full-dimensional transverse neighborhoods

On $\beta/\log N$ in a fixed compact positive interval, allow the frozen unmarked multipliers and the anchor transverse displacement to have arbitrary individual size at most $\delta_N$, where $N^4\sqrt\beta\,\delta_N\to0$. This is an explicit neighborhood in every frozen coordinate. On small angles the additional rescaled perturbation has complementary trace norm at most $C N^4\delta_N$, two mixed norms at most $C N^{-3/2}N^4\delta_N$ and soft compression norm at most $C N^{-3}N^4\delta_N$. This follows by telescoping the two endpoint Wilson resolvents with all changed edges exactly as in the proof of (2) of the one-link estimate. The corresponding change in the soft Schur matrix is $o(N^{-3}/\sqrt\beta)$: each mixed term pairs the additional mixed block with one of size at most $C N^{-3/2}(\theta+N^4\delta_N)$, or changes the complementary inverse by $C N^4\delta_N$. The change of the physical projection is bounded by $C N^4\delta_N$, uniformly on the paths. All estimates used in the two small-angle integrals persist. On the remaining supported angles the scaled determinant upper bounds follow by comparison directly to the flat field, with marked total angle at most $\pi+C N^4\delta_N$.

On unaffected faces the plaquette chords are at most $C\delta_N$. On the six affected ones they change from those of $g$ by at most $C\delta_N$. The Wilson energy therefore differs from $6(1-\cos\theta)$ by at most $C(N^4\delta_N^2+\theta\delta_N)$; multiplying by $\beta$ gives a quantity tending uniformly to zero. On a fixed small-angle interval the collar stays positive on all faces. Its log ratio on unaffected faces costs $C N^4\delta_N^2$ by central smoothness at identity, and on the six others it costs $C\delta_N$. On the large-angle tail use the global maximum $w(1)$ of the collar and the same Wilson bound. The anchor Jacobian at fixed transverse data is independent of $\alpha$. These observations prove (1) and (2) throughout the stated transverse neighborhoods and after integrating them with the same original numerator and denominator. Their unrestricted exterior vacuum probabilities have no cutoff-uniform lower estimate here.

[Haar disintegration review](resonant_holonomy_width_review.md) · [Spectral and coefficient review](resonant_holonomy_spectral_review.md).

Signed by OpenAI Codex.
