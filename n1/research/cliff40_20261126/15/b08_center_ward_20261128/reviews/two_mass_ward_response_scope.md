# Two-mass Ward response and the common prior

Independent AI review by OpenAI Codex for Issue #149. Input `eff738f723489af52e358e5f370867b6bfd8bc01`. I used the original spin matrices and clover sinks in [the worker](../physical_period/ward.cpp), the [two-mass response calculation](../physical_period/two_mass_ward_response.md) and the [two-tube endpoint claim](../physical_period/running_mixture.md).

**Six directions at one mass.** In the neutral thermal Cartan propagator let $J_u,V_u$ be the two finite-image combinations in the [pulse calculation](pulse_orbit_mass.md), $d=2(a-\cosh E)$ and $y=2\sinh E$. Its temporal-even spin matrix is $(dJ_u I+V_u\gamma_0)/2$. I reconstructed each Clifford entry from the worker's permutation and phase tables. Inserting the electric blade $\gamma_0\gamma_3$ or the magnetic blade $\gamma_1\gamma_2$ at both ends gives the following ordinary and $\gamma_0$ traces with their common spin factor removed. For $T,S$ the displayed quantities precede the centered time difference.

| Plane | $C$ | $T$ | $S$ |
|---|---|---|---|
| Electric | $(dJ_u,-V_u)$ | $(-V_u,dJ_u)$ | $(V_u,-dJ_u)$ |
| Magnetic | $(dJ_u,V_u)$ | $(0,0)$ | $(V_u,dJ_u)$ |

The spatial odd part of the inverse contributes zero to these traces. The matrix $\gamma_1\gamma_3$ conjugates the complex-conjugate Clifford matrices back to themselves in this basis. The adjoint links and spin seam are real, giving real spin traces. The raw coefficients are real analytic across any singular Wilson matrix by their undivided Grassmann polynomial representation.

For electric pulses at times zero and $t+r$ with $r=-1,0,1$, the shifted two-site profiles overlap at $2-|j-r|$ sites when $|j-r|\le1$, and at none otherwise, at lag $t+j$. Thus the three scaled autocorrelations form the tridiagonal matrix with diagonal two and off-diagonal one, of determinant four. These pulses isolate $t$ for $C$ and $t\pm1$ for the two directions of $T$. Here $dJ_u/V_u=(d/y)\tanh((N-2u)E/2)$ is strictly decreasing for $d>0$. At $p=2\pi/3$, $0<d/2<1$ on $|m|\le1/25$ and $d/y<2/\sqrt7<4/5$. At the largest allowed $p<\pi$, $|\sin p|<1/5$ and $d/2>1$, giving $d/y>5/\sqrt{26}>49/50$. Both momenta have $E>\log2$ and at $t=N/3\ge12$ the hyperbolic tangent exceeds $4095/4097$. The four-leaf spatial average has a nonzero $\cos(p/2)$ factor for both. A periodic link angle exists because the prescribed odd sine increments cancel in pairs at $j$ and $N-j$.

The two momenta therefore distinguish the two $C$ traces. For static magnetic sources the differences $V_{t+1}-V_{t-1}=-y^2J_t$ and $J_{t+1}-J_{t-1}=-V_t$ give the two additional directions of $S+T$ with second-to-first ratio $(d/y)\coth((N-2t)E/2)$. The first is below $80/99$ and the second above $49/50$. This proves rank six also at zero mass. Column scale factors may shrink with period and pulse amplitude.

**Twelve directions at opposite masses.** Multiplying every temporal link by the same commuting Cartan holonomy leaves the plaquette profiles and their neutral propagators fixed. At zero pulse the charged flat determinant at spatial momentum $k$ has its twist-dependent zeros at $\phi=\pi\pm iNE_k$ modulo $2\pi$. With $a_0=1+m$, $B=\sum_i(1-\cos k_i)$ and $a_k=a_0+B$, subtraction of the dispersion at zero yields

$$
2a_0a_k(\cosh E_k-\cosh E_0)
=(a_0^2+2a_0-1)B
+2a_0\sum_{i<j}(1-\cos k_i)(1-\cos k_j).
$$

It is strictly positive off zero for $|m|\le1/25$. The determinant nearest zeros have distances $N\log(1+m)$ and $-N\log(1-m)$ at the two masses for $m>0$. These differ since $(1+m)(1-m)<1$. Positivity of powers in the determinant product excludes cancellation of its zeros. Proportional oriented Pfaffians on any real interval would give proportional analytic determinants on squaring. Hence two arbitrarily small real holonomies separate the two flat seas. Keep those holonomies fixed, shrink the finitely many pulse amplitudes to preserve invertibility and the nonsingular two-by-two Pfaffian evaluation, and apply the six-direction test separately at each mass. Connected real analyticity extends this rank test to every nonempty open set of fine links.

**Exact marginal preservation.** Each fixed pair of elementary clover leaves carries the product of its two fundamental boundary characters under independent link-center flips. Both the adjoint-field coefficient and every bare vacuum Pfaffian are invariant. Allowing the centered sink shift, the source leaf lies within $[-1,1]$ and the sink within $[t-2,t+2]$. Their shortest cyclic separation is at least $t-3$ since $N=3t$. A time slab of smaller endpoint span cannot meet both sets. Flip a single link on the missed boundary. This reverses the character and preserves the slab test, the complete adjoint configuration, the vacuum, the center-invariant bump and product Haar. Thus cancellation holds for each leaf pair, each translate, each mass and each single slab. No joint assertion for two separated slabs is needed. For the **additive** perturbation of the Wilson weight the twelve response derivatives form the positive Gram matrix of these analytic rows on the bump. Arbitrarily small row changes are attained exactly and preserve positivity by compactness. The construction gives no uniform neighborhood size or reflection-positivity assertion for the modified weights.

**Period 45.** I read both archives' dyadic row endpoints directly, averaged 45 distinct origins for each start and mass, enlarged each row coordinate by $2^{-43}$, and mixed the two normalized one-history rows *before* multiplying. At hot probability $83/100$, the re-evaluated $10^{18}(P,\widehat\delta)/Z^2$ intervals are

| Mass | $10^{18}P/Z^2$ | $10^{18}\widehat\delta/Z^2$ | Interval for $10^9$ times the zero's hot probability |
|---|---|---|---|
| $-12/(25\beta)$ | $[-4749,-4733]$ | $[-380743,-380714]$ | $(845935409,845985905)$ |
| $+12/(25\beta)$ | $[1316,1319]$ | $[-65168,-65163]$ | $(810913307,810943280)$ |

The numerator has negative cold and positive hot endpoints, hence in positive odds it has exactly one simple zero. Multiplying the normalized fitting determinant by $(1+\mathrm{odds})^2$ gives a quadratic with three strictly negative coefficients in ascending order. In units $10^{-18}$ their upper bounds are $-48411,-157900,-518268$ at negative mass and $-12839,-33391,-87212$ at positive mass. Direct substitution of the table's probability brackets yields

$$
\frac{780747858}{10^9}<\frac{r_+}{r_-}<\frac{781203161}{10^9}
$$

for the ratio of the two critical hot-to-cold posterior odds. I also ran the [original replay](../physical_period/replay_running_mixture.py). The common-prior comparison uses $wZ_{\rm hot}(m)/Z_{\rm cold}(m)$ at their respective masses. A fixed prior $w$ gives $P(m_-)<0<P(m_+)$ exactly when it lies above the positive-mass critical prior and below the negative-mass critical prior. Such a $w$ exists exactly when the hot/cold vacuum double ratio specified in the source exceeds $r_+/r_-$. The direct rows carry no measurement of that double ratio. The archived [sea probes](../physical_period/full_sea.md) instead use periods 36 and 39 and masses $\pm1/2592$.

If the two critical priors coincide, both endpoint numerator differentials are nonzero because each crossing as a function of $w$ is simple. Independent variations of the twelve raw rows inside a cold-tube bump then give opposite strict signs and preserve the two negative endpoint determinants by continuity. If the critical priors differ, choose a strict intermediate prior first. To obtain a regular interior zero, finite-cover surjectivity of the six row derivatives in weight coordinates makes the preimages of $T=0$ and of $T\ne0$, $S\parallel T$, $C\parallel T$ codimension two in mass and parameters. Their projections to parameter space are null. On $T\ne0$, the numerator-zero hypersurface projects critically precisely at $\partial_m P=0$; Sard's theorem removes those parameter values too. All weights can stay positive on the two tubes. Continuity then gives an interior simple zero with nonzero fitting determinant.

At the unmodified positive Wilson weight this proves full rank of its twelve row responses to the specified deformations. It assigns no sign to its two endpoint numerators or fitting determinants. Even the exact tube vacuum double ratio would decide only the constant-prior orientation on the two tubes. The unrestricted exterior still contributes to every physical one-history row. [Physical endpoint conditions](../physical_period/positive_mass_spin_order.md)
