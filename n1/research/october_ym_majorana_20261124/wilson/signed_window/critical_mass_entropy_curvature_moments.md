# Curvature second moments and fixed smoothing under subextensive Wilson entropy

For Li Botao, OpenAI Codex. On the original cubic Wilson lattices $V=N^4$, $\beta=4\log N/K$, $K>0$, let $\mu$ be the pure probability and $\nu$ any positive, translation-invariant gauge probability with relative entropy $H(\nu\mid\mu)=o(V)$. For $q_p=\operatorname{tr}_{\mathbf2}U_p/2$ put $Y_p=\beta(1-q_p)$ and $E=\sum_p(1-q_p)$ over the six positive elementary planes at every site. Then
$$
 \frac\beta V\mathbb E_\nu E\longrightarrow\frac92,\qquad
 \mathbb E_\nu Y_p\longrightarrow\frac34
$$
for each plane. The variables $Y_p$ are uniformly integrable under their varying laws, also for any translated plaquette sequence. Each fixed number $n$ of the [six-staple smoothing steps](critical_mass_smoothed_dirac_count.md) satisfies
$$
 \beta\mathbb E_\nu\|\operatorname{Ad}U_e^{(n)}-
                         \operatorname{Ad}U_e\|^4\longrightarrow0,qquad
 \frac\beta V\mathbb E_\nu\sum_{p\;\mathrm{positive\ faces}}
       \|I-\operatorname{Ad}U_p^{(n)}\|^2
 =36\int_{[-\pi,\pi]^4}(1-2W(k)/16)^{2n}\frac{d^4k}{(2\pi)^4}+o(1),
                                                                    \tag{1}
$$
where $W(k)=\sum_{j\;\mathrm{axes}}(1-\cos k_j)$ and the norms are operator norms. For gauge-vector statements use a gauge-invariant law or average the common root color frame; (1) itself is gauge invariant, including the difference of the two transports at fixed endpoints.

**Energy and uniform integrability.** Gibbs' inequality $\mathbb E_\nu X\le H(\nu\mid\mu)+\log\mathbb E_\mu e^X$, first with $X=t\beta E$ and then with $X=-t\beta E$, gives for every fixed $0<t<1$
$$
 \frac{9}{2t}\log(1+t)
 \le \liminf\frac{\beta}{V}\mathbb E_\nu E
 \le \limsup\frac{\beta}{V}\mathbb E_\nu E
 \le-\frac{9}{2t}\log(1-t).
$$
Here the [pure isotropic pressure ratio](pure_su2_pressure_ratio.md) is $-(9/2)\log(1\pm t)+o(1)$ per site. Sending $t$ down to zero gives the claimed total mean.

An independent tail bound that also works without translation invariance uses the [pure exponential moment of all rough faces](arbitrary_sea_rough_low_modes.md). For $0<s<t<1/2$ and each threshold $T$ its product expansion gives
$$
 \frac{s}{V}\mathbb E_\nu\sum_{p\;\mathrm{faces}}Y_p\mathbf1_{Y_p>T}
 \le\frac{H(\nu\mid\mu)}{V}
     +6\log\left[1+(1-2t)^{-3/4}e^{-(t-s)T}\right].
$$
Taking the cutoff limit and then $T\to\infty$ proves uniform integrability for a random site and orientation. Translation invariance and the finite number of orientations give it for each individual orientation. The same entropy inequality on the binary deviation event for every bounded Lipschitz local test, using the [pure Maxwell pressure estimate](full_absolute_curvature_law.md), transfers its exponentially small pure probability to a vanishing $\nu$-probability. In particular the one-site weak law of the commonly transported $\sqrt\beta\,\operatorname{Im}U_p$ is the three-color discrete Maxwell law. Its one-plane covariance per color is $1/2$: the exact two-cochain projection at nonzero momentum has rank three and the six equivalent planes have equal averaged diagonal. The bounded mean of $Y_p$ implies $q_p\to1$ in probability. On $q_p>0$, $Y_p=|\sqrt\beta\,\operatorname{Im}U_p|^2/(1+q_p)$. Thus $Y_p$ converges in distribution to half the squared Maxwell color vector, of mean $3/4$, and uniform integrability gives convergence of the means. Equivalently the nonnegative six one-plane lower limits already exhaust the isotropic mean $9/2$; convergence of these nonnegative first moments to their weak limits' moments would suffice for uniform integrability.

**Smoothing.** At fixed $n$ the nonlinear update and unitary telescoping bound both its plaquette chord and its link displacement by $C_n$ times a sum of fundamental plaquette chords within a fixed neighborhood. The square of a fundamental chord is $2(1-q_p)$. Passing to the adjoint costs only a fixed norm factor. Therefore $\beta$ times each squared smoothed chord or squared link displacement is uniformly integrable by the finite-neighborhood tail bound. Each unscaled displacement tends to zero in probability and is uniformly bounded by two. Multiplying its uniformly integrable scaled square by its unscaled square proves the fourth-power conclusion in (1). This does not assert bounded fourth moments of the scaled displacement.

In the finite tree frame the scaled smoothed plaquette vector converges in distribution to the $n$-step linear curl update of the original Maxwell field. To see this, first restrict to any large fixed bound on the finitely many scaled input vector parts and to positive real parts; the complement probability tends to zero as that bound increases. Each tree-reduced link is then a product of a fixed number of rooted plaquettes, and the Taylor remainder in the scaled output is $O_n(\beta^{-1/2})$ at each fixed bound. The preceding weak finite-patch law supplies joint convergence of the first-order terms. The linearized step is $I-dd^*/16$ on exact two-cochains, with scalar Fourier multiplier $1-2W(k)/16$. Since the adjoint chord of a unit quaternion equals twice the magnitude of its imaginary part, the squared output has factor four, the color multiplicity is three and the trace of the exact two-cochain projection is three. Uniform integrability of the scaled squared output now gives exactly (1). The same truncation and the concentration of bounded Lipschitz local translation averages give convergence in probability, in fact in $L^1$, of the scaled sum over all six faces and all spacetime sites, divided by $V$, to the integral in (1): truncate the fixed local output with a smooth bounded cutoff on the scaled input variables and use the tail bound for the discarded contribution. No uniformity in a growing $n$ is used.

**Measures covered.** This proof applies directly to pure Wilson, the [arbitrary vanishing-mass absolute Pfaffian law](full_absolute_curvature_law.md), and the [positive-orientation conditioned matched vacuum and first-complement laws](critical_mass_matched_first_approach.md) at all sixteen real sea seams, each with its own normalization. It also applies to the full complementary-comass probabilities at degrees $j=o(V)$ on the thermal sea with arbitrary $m_N\to0$: their clipped upper on $E/V\le\beta^{-1/2}$ and their lower $9^{-j}Z_m$ give the same limiting pressure, while the pure half-stiffness bound excludes the complement exponentially; inserting these bounds in the entropy identity gives $o(V)$ as in [the general comass proof](arbitrary_sea_rough_low_modes.md). On the strict compatible subpole band the normalized maximum over all weighted comasses agrees with the positive vacuum on unmarked fields, and its variation difference from the thermal absolute probability is $O(e^{-c\beta^2})$ after the [lift and seam comparisons](critical_mass_subpole_signed_chessboard.md). All tests in (1) are bounded by $C_n\beta$ after scaling, so this variation error is negligible, including for any of the sixteen real seams. The same comparison transfers these specific expectations to the strictly subpole normalized oriented vacuum, keeping the positive-law hypotheses explicit for the uniform-integrability proof. Finite families and uniformly stated mass ranges follow by applying the argument to every permitted sequence.
