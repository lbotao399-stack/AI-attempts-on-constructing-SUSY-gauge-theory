# The signed Ward comparison on equal-volume Haar neighborhoods

Wilson–Majorana B08, [Issue 107][issue], input [a83c41a1][input]. Li Botao, human operator. OpenAI Codex, calculation. At either fixed mass $m=-1/2,-1/2592$ the [equal-action flux comparison][flux] extends to ordinary product Haar restricted to two explicit sets, with independent **nonabelian** fluctuations on every link. Both sets have the same Haar volume. On each history retain the original Wilson factor at $\beta=4\log N$, the oriented Majorana Pfaffian, the full current, time $t=N/3$ and its antiperiodic seam. In original undivided units the ratio of the pulse numerator to the uniform numerator on these two restrictions is
$$
 -\frac14+O_m(N^{-1}).
$$
The two signs are strict for every sufficiently large $3\mid N$. The proof uses a bound at the free temporal decay rate on the original inverse.

## A time-slice resolvent bound for smooth links

Put $a=1+m$ and $M=-\log a>0$. Assume every adjoint plaquette differs from identity by at most $C/N^2$ in operator norm. All constants below may depend on $C$ and the fixed mass. Multiply the forward and backward temporal Wilson hops by $e^{i\xi}$ and $e^{-i\xi}$, respectively. At real $\xi$ these are unitary twists; at imaginary part of magnitude $\rho<M$ the tilted operator on the free infinite lattice has inverse norm at most $C_m/(M-\rho)$. Indeed, at fixed spatial momentum the free pole energy is at least $M$ by the [dispersion calculation][flux]. At any nonzero time lag $h$ the free inverse coefficient has norm at most $C_m e^{-M|h|}$ by the two spin residues, and its zero-lag coefficient is bounded by the reciprocal free gap. The absolute time sum after the tilt is bounded by $C_m[1+2/(e^{M-\rho}-1)]$. Multiplication by the tilted stencil gives identity by the same absolutely convergent convolution.

In each cutoff cube of radius $\lfloor N/10\rfloor$ the ordered-path gauge now works for noncommuting links: moving one extra step past the rooted path inserts at most $C'N$ conjugated plaquettes or inverses. The chord of their ordered product is at most the sum of their chords. Thus the adjoint links differ from identity by at most $C''/N$ in the cube. The bounded factors $e^{\pm\rho}$ preserve this estimate for the tilted stencil. Apply the [square partition of translated cutoffs][log] and its commutator estimate to the finite twisted operator. Localizing also the output gives a lower singular bound $(M-\rho)/C_m-C'_m/N$, uniformly for all real parts of $\xi$ and both signs of its imaginary part. On the finite torus this gives an inverse of norm at most $C_m N$ throughout
$$
 |\operatorname{Im}\xi|\le \rho_N=M-K_m/N
$$
for a sufficiently large fixed $K_m$ and all sufficiently large $N$. If two such fields are within $\varepsilon$ in maximum fundamental link chord, their tilted matrices differ by at most $C_m\varepsilon$. The resolvent identity bounds the inverse difference by $C_m N^2\varepsilon$ throughout the same closed strip.

For a slice-to-slice inverse block at time difference $h$, shifting $\xi$ by $2\pi/N$ conjugates the operator by a periodic time phase. Hence the block as a $2\pi$-periodic function of $\xi$ has Fourier support on one residue class $h$ or $-h$ modulo $N$, with the choice fixed by the direction convention. Its coefficients in operator norm are at most $C_mN e^{-\rho_N|j|}$ by shifting the contour in the analytic strip. At $\xi=0$ summing the residue class retains both thermal arcs. If $d$ is the shorter cyclic distance between the two slices, the full sum is bounded by $2e^{-\rho_Nd}/(1-e^{-\rho_N N})$. Since $d\le N/2$, the original slice block and its difference between the two fields have the bounds
$$
 \|(D_m^{-1})_{t_1,t_0}\|\le C_m N a^d,\qquad
 \|(D_m^{-1}-D_m^{\prime-1})_{t_1,t_0}\|\le C_m N^2\varepsilon a^d.     \tag{1}
$$
The temporal Fourier argument uses the original antiperiodic operator as its untwisted value. The gap and (1) require the displayed smoothness assumption.

## Stability of the original signed Haar weight and source

Vary each fundamental link of either representative by an arbitrary element of chord at most $\varepsilon=N^{-4}$ from identity. This also allows the center lifts and Cartan shifts of the [orbit calculation][flux] as base fields. The adjoint plaquette hypothesis persists. On any lift the fundamental clovers have norm $O(B)$, $B=2\sin(2\pi/N^2)$, and they change by $O(\varepsilon)$. For a spatially origin-averaged source use $N^{-3/2}$ times the constant vector on both sides. The change in each of the original signed-vacuum-divided rows $c_i,s_i,\tau_i$, including centered time differences, is bounded in absolute value by
$$
 C_m a^{t-1}\left[N\varepsilon(B+\varepsilon)
                              +N^2\varepsilon B^2\right]
 \le C_m B^2a^{t-1} N^3\varepsilon .                                  \tag{2}
$$
Apply (1) with $d=t,t\pm1$, first replacing the two endpoint clovers and then the propagator. The grouped spin and colour factors are fixed. The original pole row scale survives in (2).

For the vacuum comparison use the local logarithm at each trace order $j$ from [the flux matching proof][log]. Apply the **base field's** local gauge to both adjoint fields on the cube of radius $2j+2$. For $j\le J=\lfloor N/32\rfloor-1$ the base link logarithms $\xi_e$ have norm at most $C(j+1)\theta$ for $\theta=2\pi/N^2$. In the same frame the perturbed logarithms are $\xi_e+\Delta_e$ with $\|\Delta_e\|\le C\varepsilon$, by the local matrix logarithm near identity. All are extended by zero outside the cube. The first derivative of the single-site spin-colour trace at identity vanishes in **every** such direction: each term has one traceless adjoint generator against the identity colour transport. For the path with links $\exp(s(\xi_e+v\Delta_e))$, $s,v\in[0,1]$, the free singular gap persists uniformly. Integrating the second derivative of the local trace in the directions $\xi+v\Delta$ and $\Delta$ bounds the traced difference. The differentiated product of $j$ factors divided by $j$ costs at most $C_m(j+1)q_m^{\max(0,j-2)}$ times the two direction norms, with $q_m<1$ as in the preceding proof. Summing over orders and sites gives
$$
 \left|\log\frac{\operatorname{Pf}_{\rm perturbed}}
                       {\operatorname{Pf}_{\rm base}}\right|
 \le C_m V(\theta\varepsilon+\varepsilon^2)+C_m Vq_m^J,qquad V=N^4 .
$$
Both orientations stay positive along these small perturbations by the untilted gap and mass continuation on the base fields. Even on a nonflat center lift each fundamental plaquette is within $C\theta$ of $I$ or $-I$. The change of its half-trace on a chord perturbation $O(\varepsilon)$ costs $C(\theta\varepsilon+\varepsilon^2)$, by the quadratic quaternion chord formula about the nearest central element. The change of the full Wilson exponent is at most $C\beta V(\theta\varepsilon+\varepsilon^2)$. These bounds apply to every link fluctuation in the product ball.

## Ordinary Haar subsets

Fix the nonexceptional direction-three toron of the [representatives][flux]. For each field take the union of maximum-chord product balls of radius $N^{-4}$ about all its distinct periodic translations. There are exactly $N^3$ centers in either union. Direction three is static. A nonzero displacement in direction one changes the magnetic direction-two link by a chord at least $2\sin(\theta/2)$. With direction one fixed, a nonzero time displacement changes a direction-one angle away from the magnetic seam. For uniform electric flux the nonzero difference is an integer multiple of $\theta$ of magnitude below $2\pi$. For the pulse the temporal primitive lies in $[0,6ku]$ with $u>\theta$ and has no shorter period, since its increments have a single proper run of positive bonds. If both displacements vanish, a nonzero direction-two displacement changes the magnetic compensating seam by a chord at least $2\sin(N\theta/2)$. These lower bounds exceed twice the ball radius for large $N$. The two unions are also disjoint: some electric faces of each translated pulse have angle zero, while every electric face of the uniform representative has angle $\theta$. A change of four links by at most $\varepsilon$ costs at most $4\varepsilon$ in plaquette chord.

If $b_N$ is the one-link Haar mass of the chord ball, each union thus has unweighted product Haar mass exactly $N^3 b_N^{4V}$. Integrating first over independent full $SU(2)$ balls and then averaging over distinct translates gives precisely normalized Haar on the union. The Wilson action and Pfaffian are translation invariant, so within this integral one may average the original source over origins, transporting the temporal seam. Equations (1)–(2) and the vacuum bounds give row errors $O_m(N^{-1})B^2a^{t-1}$ and a relative vacuum error $O_m(\log N/N^2)$ on either averaged family, before their two independent products are taken. The two equal Haar masses cancel in the raw ratio. Using [vacuum matching][log] and the original determinant gives the stated $-1/4+O_m(N^{-1})$. The mixed numerator for a prior $w$ assigning weight to the uniform union again has a unique simple zero at $1/5+O_m(N^{-1})$ for sufficiently large $N$, by the same affine row and first-derivative estimates. Each union individually also keeps its sign at radius $c_m N^{-3}$ for sufficiently small fixed $c_m>0$, by (2) and the strict orbit margins.

Independent convolution of the same balls around the gauge, center and Cartan-toron orbit measures likewise preserves their signed estimates. Use the uniform priors on lifts before the Wilson reweighting. All positive-face lifts still pass the mean-excess cut; changes in the indicator on other lifts cost at most their $O(N^{-21})$ center probability with the preceding row bounds. This convolution gives full-dimensional weighted probes. The exact ordinary-Haar volume formula applies to the two translation unions above. Their complement remains part of the unrestricted Ward integral.

## Contribution in the unrestricted signed vacuum units

For either **ordinary translation union** above, denote its signed vacuum by $Z_{\rm union}$ and its raw two-history numerator by $P_{\rm union}$. The one-link chord ball of radius $N^{-4}$ is the quaternion cap of angle $\alpha=2\arcsin(N^{-4}/2)$. Integration of the radial Haar density $2\sin^2 v/\pi$ gives
$$
 b_N=\frac{\alpha-\sin(2\alpha)/2}{\pi},\qquad
 \lim_{N\to\infty}N^{12}b_N=\frac{2}{3\pi}.
$$
The untilted gap and the bounded Wilson operator put $|\log\operatorname{Pf}|\le C_m V$ on both unions for large $N$, with positive orientation. Their Wilson action $E$ is bounded independently of $N$. For the full vacuum the [signed floor and cofactor bound][floor] give $(1+m)^{6V}Z_{\rm g}\le Z_m\le(8+m)^{6V}Z_{\rm g}$, where $Z_{\rm g}$ is the pure gauge partition with probability Haar. Taking every link within chord $\beta^{-1/2}$ of identity costs at most $6V\log\beta+C V$ in negative log Haar mass, and on this event the plaquette chord is at most $4\beta^{-1/2}$, so $\beta E\le C V$. Hence $-6V\log\beta-CV\le\log Z_{\rm g}\le0$. The computed restricted determinant in its own vacuum units has magnitude bounded above and below by positive mass-dependent multiples of $B^4a^{2t-2}$. Since $\beta=4\log N$, the exact volume and these bounds give
$$
 \lim_{\substack{N\to\infty\\3\mid N}}
 \frac{\log(Z_{\rm union}/Z_m)}{N^4\log N}=-48,\qquad
 \lim_{\substack{N\to\infty\\3\mid N}}
 \frac{\log(|P_{\rm union}|/Z_m^2)}{N^4\log N}=-96.                  \tag{3}
$$
Each restriction thus carries a definite sign but very little of the full integral.

There is also a bound on the cross terms with the rest of the gauge ensemble. Write $P_{\rm rest}$ for the original numerator with both histories restricted to the complement of both unions. Under pure Wilson probability the union bound for a hit on either history is at most $4N^3 b_N^{4V}/Z_{\rm g}$. The two undivided cofactors cost at most $e^{C_m V}$ times the sum of their external row-norm products in signed vacuum units against pure Wilson probability, by [the signed estimate][floor]. The original four-leaf clovers are bounded per site; their fixed spin traces, spatial sums and centered differences give at most a polynomial in $N$ for the external factor. Thus
$$
 \limsup_{\substack{N\to\infty\\3\mid N}}
 \frac{1}{N^4\log N}\log\frac{|P-P_{\rm rest}|}{Z_m^2}\le-48
$$
with $\log 0=-\infty$. This controls all omitted independent-history pairs without assuming a sign for $P_{\rm rest}$.

Distinct internal OpenAI Codex reviewer `scope_review` checked the tilted inverse, seam and contour argument, local vacuum comparison and the polynomial radii, and supplied the disjoint-translate equal-volume proof. [Exact replay](check_flux_vacuum_matching.py) checks the antiperiodic tilted shift identity and translation separations for even and odd examples.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a83c41a1aaef83e6aa780dc442d00f5618532367
[flux]: ward_matched_flux_orbits.md
[log]: ward_flux_vacuum_matching.md
[floor]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_tuning_existence_20261128/inputs/wilson_mass_normalization.md
