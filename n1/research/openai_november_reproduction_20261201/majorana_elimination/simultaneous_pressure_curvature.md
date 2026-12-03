# A simultaneous cutoff and zero-valence-mass limit for the Majorana pressure

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14/C18, [Issue 107][issue], input [754083e6][input]. The November massive-QCD lemma [sheer][qcd] uses an integrated norm and a uniform bound on the test. The chiral SU(5) lemma [paid][su5] uses the marked integral and its own nonzero partition. We estimate the corresponding physical Majorana insertion on the original thermal torus.

Use the notation of [the pressure calculation][pressure], including the coefficient $c$ in its equation (2), the lattice volume $V=N^4$, $3\mid N$ and $\beta=4\log N$. For $j=0,1,2$, $\partial_u^j$ acts only on the positive-valence Pfaffian $p_u$ inside the expectation. For $0<b<77/100$ and any nonnegative $\rho_N\to0$, uniformly on
$$
 -b/\beta\le m\le\rho_N,\qquad
 \beta^{-1/60}\le u\le 1/2592
$$
within the bare mass cap, the normalized original signed sea expectation at $m$ obeys
$$
 \frac{\beta}{V}\left\langle \partial_u^j
       \log\frac{p_u(U)}{p_u(I)}\right\rangle_m
      =c^{(j)}(u)+O_b\!\left(\beta^{-1/60}\log^{14}\beta\right).       \tag{1}
$$
The same estimate holds in pure Wilson probability. In particular at $m=-12/(25\beta)$, any such $u\to0$ gives $c(0),c'(0),c''(0)$ respectively. The temporal spin seam is antiperiodic throughout.

## Oriented elementary face covariance

Put $\delta=\beta^{-1/2}$ and $A=\lfloor\beta^{1/4}\rfloor$. For a positively oriented elementary face write $X_I(z)$ for its based quaternion imaginary vector divided by $\delta$ in the coordinate tree rooted at zero. As in [the two-point Hodge calculation][hodge], subtract the infinite Maxwell curl projection $\Pi_{IJ}(z)$ from $\langle X_I(z)\cdot X_J(0)\rangle_m/3$ and call the difference $E_I(z)$ for fixed plane $J$. Root color invariance recovers all color components. The angular extension of [the full spatial proof, equation (4)][angular] gives the Hodge input
$$
 |E|\le C_b,\qquad |(d+d^*)E(z)|\le C_b\delta(1+|z|)
$$
inside the doubled ball of radius $A$, and its centered-clover covariance bound for every pair of planes. These estimates use the good-set local inverse bound and the undivided cofactor estimate on its complement. For pure Wilson probability the same identities follow by single-edge Haar integration with the Pfaffian derivative absent. The [pure single-face exponential moment][pure] controls cube remainders and path reordering. The straight skew face comparison uses the positive pure transfer kernel in either axis, with no fermion seam to rotate. These give the same diagonal and centered bounds by the proof of [the Hodge estimate][hodge] and the [centered reflection argument][centered].

Let $L=\lceil200\beta^{1/60}\log\beta\rceil$ and $|z|\le C L$. Apply one unit difference to the cutoff kernel representation of $E$ in the Hodge proof. The first difference kernel is bounded by $C(1+|w-z|)^{-4}$. Its convolution with the bulk input costs $C_b\delta[A+(1+|z|)\log(2A)]$ by shell summation. The cutoff commutator has size $C_b/A$ at distance at least $A/2$ from $z$ and costs $C_b/A$. Thus each fixed bounded translation changes the discrepancy by at most $C_b[\beta^{-1/4}+\delta(1+L)\log(2+\beta)]$.

The positive oriented plaquettes in a centered clover are its four translates with their short corner transports. Translating the second base to the root and sorting both words changes a paired moment by at most $C_b\delta(1+L)^2$. Indeed a loop of length $C(1+L)$ fills with at most $C(1+L)^2$ faces, each with chord of fixed $L^p$ norm $C_{b,p}\delta$ in the absolute law. Hölder controls its product with both scaled faces. The signed law has bounded total variation relative to the absolute law by [clipped normalization][clip]. The flat linearization is independent of these transports. Hence the mean over the sixteen translated elementary discrepancies differs from any one by the two errors just bounded. The centered bound has constant part $[\delta\log(2+\beta)]^{2/3}\le C\beta^{-1/4}$. For **every** pair of elementary planes this gives
$$
 |E_I(z)|\le C_b[\beta^{-1/4}+\delta(1+L)^2\log(2+\beta)].             \tag{2}
$$
An inverse face changes the imaginary vector sign and a change of corner translates and conjugates it. Both operations above thus apply also to the signed face occurrences in a rooted link.

## The local hopping polynomial

Divide the sum of the four directional Wilson hops by four and denote this contraction by $K(U)$. Each summand before division is unitary, including the spin seam. In the flat-subtracted log Pfaffian per site use half the real spin-color trace of the diagonal of
$$
 -\sum_{\substack{n\ge1\\\mathrm{hop\ lengths}}}
  \frac{1}{n}\left(\frac4{4+u}\right)^n [K(U)^n-K(I)^n].
$$
Translation invariance supplies the volume factor. The $j$th mass derivative of the scalar coefficient costs at most $C_j n^{j-1}e^{-un/5}$ on the cap. The part above $L$, scaled by $\beta$, is bounded by $C\beta (1+u^{-3})e^{-uL/10}$. Terms of length $\le L<N/8$ lie in one embedded coordinate patch. Move the seam outside and frame each link by the coordinate paths from the trace site.

Write $X_e$ for the shortest adjoint rotation logarithm of the framed link $e$. Appending one step and restoring the coordinate order commutes it past at most $C L$ single steps. The link is therefore an ordered product of at most $C L$ transported elementary face rotations or their inverses. Its logarithm has $L^p$ norm at most $C_{b,p}\delta L$. After dividing by $\delta$, its linear part is the sum of the oriented transported $X_I$'s acted on by the derivative of the adjoint representation at the identity. The $L^p$ difference costs $C_{b,p}\delta L^2$. Indeed the error of replacing a product of unitary rotations minus identity by the sum of their deviations is bounded by the sum of pairwise chord products by telescoping. Replacing each rotation by its quaternion linearization costs the sum of squared fundamental chords. Finally the difference between a shortest logarithm and the corresponding rotation minus identity is bounded by a constant times its squared chord, also at the cut locus. These arguments use absolute moments for fixed $p$; on all signed comparisons use [clipped normalization][clip].

For each pair of the resulting elementary factors, the two words and the coordinate word between the face bases differ by a filling of size $CL^2$. The preceding Hölder bound pays $C_b\delta L^2$ per pair. Under the Maxwell law each linearized framed link is the same sum of curls in a common frame. For any two links and fixed Lie coordinates the discrepancy between their scaled logarithm second moment and the rooted Maxwell moment is thus at most
$$
 C_b\big[L^2\beta^{-1/4}+\delta L^4\log(2+\beta)\big].                 \tag{3}
$$
The product-linearization error costs $C_b\delta L^3$ by Cauchy–Schwarz. This estimate uses at most $C L^2$ ordered face pairs and keeps their orientations.

Interpolate the framed links by $\exp(tX_e)$. The first derivative of the local trace at flat vanishes by constant color conjugation. At order $k\le3$ the operator derivatives of $K$ along this path have norm at most $C_k\max_e\|X_e\|^k$, restricting to the patch and setting exterior logarithms to zero. Differentiating $K^n$ costs at most $C_k n^k\max_e\|X_e\|^k$ since every undifferentiated $K$ is a contraction. The ball has $CL^4$ links, hence $\mathbb E_{\rm abs}\max_e\|X_e\|^3\le C_b\delta^3 L^7$ by summing third moments. Taylor's integrated remainder after scaling by $\beta$ therefore costs at most $C_b\delta L^{j+10}$ in the truncated trace. Each fixed unit-coordinate pair in the flat Hessian costs at most $C n^2$, including two derivatives on the same hop. There are $CL^8$ link pairs. Inserting (3) and summing the differentiated coefficients through $L$ gives a total error bounded by
$$
 C_b\big[\beta^{-1/4}L^{j+12}
       +\delta L^{j+14}\log(2+\beta)+\delta L^{j+10}\big].             \tag{4}
$$

Use the **infinite** stationary Gaussian link potentials with covariance $1/\widehat k^2$ of [the pressure proof][pressure]. Their site variances are finite in four dimensions and their curls have covariance $\Pi$. Within the patch their linear change to the coordinate tree is a vertex gradient. The site trace is gauge invariant and its first link derivative is zero at flat. Differentiating gauge invariance in another direction proves that its flat Hessian annihilates a gradient in either slot. One may extend the vertex gradient by extending its vertex values off the patch. Consequently the quadratic term in (3) has exactly the stationary Gaussian expectation of the length-$L$ polynomial. The ordinary finite-hop stencil agrees with that on the infinite lattice inside the patch.

At length $n$ the maximum link potential in the stationary Gaussian ball satisfies $\mathbb E\max_e\|A_e\|^2\le C(1+n)^4$, by summing link variances. The omitted Hessian tail is bounded by $C_j(1+u^{-j-6})e^{-uL/10}$ using the $n^2$ derivative bound. For each positive $u$ the full stationary Hessian equals the momentum integral $c(u)$ of [the pressure proof, equation (2)][pressure], and its first two derivatives can be taken in this series by local uniform absolute convergence. Both tails are negligible since $uL\ge200\log\beta$. In (4) the largest power at $j=2$ is $-1/4+14/60=-1/60$. This proves (1).

## The dynamical positive sea

For $m=u\to0$ in this window, Jensen under pure Wilson probability and under the positive physical probability bounds $\log[Z_m/(p_m(I)Z_{\rm g})]$ between their expectations of $\log[p_m(U)/p_m(I)]$. Applying (1) at $j=0$ gives
$$
 \frac{\beta}{V}\log\frac{Z_m}{p_m(I)Z_{\rm g}}\longrightarrow
 c(0)\le-\frac9{413},\qquad
 \frac{\beta}{V}\partial_m\log\frac{Z_m}{p_m(I)Z_{\rm g}}
 \longrightarrow c'(0).
$$
The second statement is (1) at $j=1$ evaluated on the same sea after differentiating the partition. Both relative entropies between this sea and pure Wilson probability, multiplied by $\beta/V$, tend to zero by the same two Jensen bounds.

On $[\beta^{-1/60},1/2592]$ the same-mass readings of orders one and two converge uniformly to $c'(m)$ and $c''(m)$ in absolute error. Otherwise a violating sequence has a subsequence with mass tending to zero, covered by (1), or a positive accumulation point, covered by the fixed-interval [insertion formula][pressure]. Integrating the exact variance identity in that proof from the moving lower endpoint to $1/2592$, the two endpoint errors and the integral of the same-loop error tend to zero. The variance is nonnegative. Thus the **full** dynamical susceptibility satisfies
$$
 \int_{\beta^{-1/60}}^{1/2592}
 \left|\frac{\beta}{V}\partial_m^2\log\frac{Z_m}{p_m(I)Z_{\rm g}}
             -c''(m)\right|\,dm \longrightarrow0 .
$$
The negative-sea result (1) uses a positive valence insertion. B08.3.3 still requires the negative side of the original signed physical Ward numerator.

## Varying the physical signed sea across zero

Fix $M>0$ and $-b/\beta\le m\le M/\beta$. Differentiating at finite volume inserts the full mass cofactor. At a nonsingular field it equals $p_m(U)\operatorname{Re}\operatorname{Tr}D_m(U)^{-1}/2$. At a zero we use the polynomial derivative $\partial_m p_m(U)$. Throughout this interval,
$$
 \frac1V\left|\partial_m\log\frac{Z_m}{p_m(I)Z_{\rm g}}\right|
 \le C_{b,M}\beta^{-1/2}.                                               \tag{5}
$$
Put both unit source rows at the same site in [the two-sided inverse identity, equation (3)](growing_clock_gluino_sources.md). On the angular good set its $L^1$ error relative to the infinite massless free diagonal is $C_{b,M}\delta$ for each spin-color entry. The cutoff at $\lfloor\beta^{1/4}\rfloor$ gives each residual energy norm $C_{b,M}(\beta^{-1/4}+\delta\beta^{1/4}+|m|\log\beta)$ in $L^2$. Their product and the direct Born inner product cost $C_{b,M}\delta$. The [angular extension][angular] supplies the same good-set inverse form bound and absolute face moments for $b<77/100$. Each undivided two-row cofactor on the exceptional set costs $C_b\beta e^{-c_b\beta^2}$ in signed partition units.

For the thermal free mesh the mass derivative of its inverse at momentum $p$ has norm at most $C\,\mathrm{dist}(p,0)^{-2}$ for either mass sign by the squared denominator in [the pressure calculation][pressure]. Its mesh average is bounded uniformly by shells, since the temporal grid has a half-step offset. Thus matching the free diagonal mass costs $C|m|$. At zero mass the Riemann sum error is $C/N$: outside the bounded number of cells within distance $C/N$ of the origin use $\|\nabla_p S_0\|\le C\,\mathrm{dist}(p,0)^{-2}$; the near cells and their mesh points cost $C N^{-3}$. The bounded free diagonal times the exceptional vacuum weight is negligible. Summing the diagonal trace proves (5).

Integrating (5) between any $m_1,m_2$ in this interval yields
$$
 \left|\frac{\beta}{V}\log\frac{Z_{m_2}\,p_{m_1}(I)}
                                      {Z_{m_1}\,p_{m_2}(I)}\right|
 \le C_{b,M}\sqrt\beta\,|m_2-m_1|
 \le C_{b,M}(M+b)\beta^{-1/2}.                                          \tag{6}
$$
The scaled flat-subtracted pressures at $-12/(25\beta)$ and zero therefore have the same subsequential limits. The intervening masses are estimated by [the narrow-strip calculation](running_signed_pressure_curvature.md).

Write $\kappa_m$ for the normalized signed gauge measure and use the $L^1$ norm of its density relative to pure Wilson probability. Subtract $\partial_m\log p_m(I)$ times $p_m$ from $\partial_m p_m$ **before** taking its absolute gauge integral. The good-set and absolute exceptional bounds summed over the $12V$ diagonal coordinates give at most $C_{b,M}V\delta$ in signed partition units. Subtracting the actual mean to differentiate $\kappa_m$ costs the same order by (5) and $\|\kappa_m\|_1=1+O_b(e^{-c_b\beta^2})$. Hence
$$
 \|\kappa_{m_2}-\kappa_{m_1}\|_1+
 \|\kappa_{m_2}^{\otimes2}-\kappa_{m_1}^{\otimes2}\|_1
 \le C_{b,M}\frac{V}{\sqrt\beta}|m_2-m_1|.
$$
For the product use the two distinct integrations and the product derivative. This compares any common unit bounded gauge mark at steps $o(\sqrt\beta/V)$ even across zero. A mass-dependent Ward insertion additionally carries its own derivative.

Distinct OpenAI Codex AI reviewer `scope_review` checked the unit-difference Hodge estimate, the sixteen-leaf comparison, the transported-face products, the cutoff exponents, the infinite stationary Gaussian Hessian both positive-sea pressure limits, and the microscopic signed-pressure and density comparisons. [Finite path and scale checks](check_simultaneous_pressure.py)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/754083e61b016004fcf2ecfa3fafdd1ecddb4b28
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[pressure]: endpoint_pressure_curvature_coefficient.md
[hodge]: quantitative_magnetic_ward_probe.md
[angular]: full_spatial_ward_mass.md
[centered]: spatial_window_ward_mass.md
[pure]: endpoint_reference_entropy.md#one-common-rooted-curvature-law
[clip]: all_period_clipped_normalization.md
