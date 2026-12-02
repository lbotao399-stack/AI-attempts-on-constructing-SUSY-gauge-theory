# Mass response on four fixed lower-sea fields and their conditional Wilson–Majorana laws

Wilson–Majorana B08, [Issue 107][issue]. Human operator Li Botao. OpenAI Codex calculation. Use the complete November [mass/current calibration][qcd] with the original adjoint Wilson rows at period 36, physical lag 12 and stiffness $4\log36$. Hold fixed the final trajectory-48 fields of lower-sea seeds 209969, 210225, 210481 and 210737. Vary the valence mass continuously across $[-1/2592,1/2592]$. The earlier [matched endpoint comparison][matched] changes the sea mass as well and uses different checkpoints.

The four-field mean over distinct pairs gives a strictly negative numerator and denominator throughout the mass interval. For the mean numerator $P$, mean denominator $\widehat\delta$ and the derivative with respect to bare valence mass $m$, the replay gives
$$
 \begin{aligned}
 -15715580 &\le 10^{18}P\le -15509449,\\
 -40145574 &\le 10^{18}\widehat\delta\le -39556853,\\
 0.79719 &\le \frac{d}{dm}(P/\widehat\delta)\le 0.80789 .
 \end{aligned}
$$
The derivative remains positive after any one seed is deleted. These wider enclosures also cover the conditional laws below with fixed distinct-pair probabilities.

Each field uses the four source origins $0,9,18,27$, with the complete spatial clover, centered differences and antiperiodic gluino. The [frozen polynomial solver][solver] solves the resolvent recursion through degree five in $2592m$, retaining the residual of every spin column, its degree-five norm, and the three actual sink norms for that column. The [frozen interval replay][curve] includes the inverse remainder and its derivative on the whole cap, using the measured massless spatial floor above $1/100$. All 96 lower-endpoint projection intervals intersect the independent direct solver intervals from trajectory 48. We evaluate the resulting polynomials and their derivatives on 64 equal rational subintervals and use the product and quotient rules for the six oriented distinct-seed pairs. The derivative with respect to $2592m$ is multiplied by $2592$.

## The original sea inside each measured neighborhood

Center a ball at each recorded normalized gauge field by requiring every link quaternion chord to be at most $\eta=2^{-90}$. Each ball has positive Haar measure. Within it the perturbed Wilson matrix differs by at most $8\eta$ in operator norm. Its inverse throughout the bare mass cap has norm at most 106 because $1/100-1/2592-8\eta>1/106$. Continuation from positive mass fixes the positive Pfaffian throughout the ball. On a fixed ball use the normalized restriction of the **original mass-dependent** Wilson–Majorana law, with weight $e^{-\beta E}p_m$.

For one of the six bare row readings $Y$ at a fixed origin the original [clover continuity estimate][tube] gives center-to-ball bounds
$$
 \begin{aligned}
 |Y-Y_{\rm center}|&\le r=4\eta(2\cdot48\cdot12\cdot106
                          +12^2\cdot8\cdot106^2),\\
 |\partial_mY-\partial_mY_{\rm center}|&\le
 4\eta(2\cdot48\cdot12\cdot106^2+12^2\cdot16\cdot106^3).
 \end{aligned}
$$
The second line uses $\partial_m D_m^{-1}=-D_m^{-2}$ and telescopes the two inverses. The original Pfaffian has logarithmic mass derivative $\tfrac12\operatorname{Tr}D_m^{-1}$. This varies from its center value by at most $6\cdot36^4\cdot8\eta\cdot106^2$. Differentiating the normalized integral on the fixed ball adds the covariance of $Y$ with this log derivative. Its modulus is at most twice $r$ times that last bound, by centering both factors on the measured field. All quantities are differentiable under the compact integral by the uniform floor. The certificate pads each original projection and derivative with these errors before forming products of independent means. The four-origin mean uses the same translations at every mass.

Using two independent draws from **one** such interacting ball gives the following results everywhere on the cap. The indices are in the seed order above. Both original mean determinants are negative on each ball.

| Ball | Lower bound on $d(P/\widehat\delta)/dm$ | Upper bound |
|---:|---:|---:|
| 0 | 18961.60018 | 73725.60943 |
| 1 | −2.75729 | −2.68264 |
| 2 | −1.05141 | −0.97717 |
| 3 | 0.93261 | 0.93870 |

There is also a conditional law with zero Ward-ratio derivative at any prescribed mass in the cap. Use the two fixed balls indexed 1 and 3. Weight the original law by $\lambda\mathbf1_{B_1}+(1-\lambda)\mathbf1_{B_3}$ for a constant $0\le\lambda\le1$. After normalization, the ball probabilities depend on $m$. At every $m$ the two-history denominator is a quadratic in these probabilities with the two pure-ball coefficients and the symmetrized mixed coefficient. All three are strictly negative: the mixed denominator times $10^{18}$ lies in $[-180731917,-178258075]$ on the full cap. The analogous mixed numerator lies in $[-67938079,-67134343]$. Thus neither integrated determinant vanishes anywhere in this interpolation. At the chosen mass the derivative of the ratio is continuous in $\lambda$ by differentiation of the two positive finite integrals. At $\lambda=0$ it is positive and at $\lambda=1$ it is negative by the table. The intermediate value theorem gives a fixed spectator with exactly zero derivative at the chosen mass. This argument keeps the mass dependence of the **between-ball** weights. The result concerns these restricted laws; the full Haar integral includes their complement.

[Raw output and final-field receipts](rhmc_ward_valence_curve.json.xz) · [Exact replay](check_rhmc_ward_valence_curve.py). Run `python3 -IB check_rhmc_ward_valence_curve.py` in a clone with the frozen source object, or pass `--source-dir` pointing to the three matching original replay modules. Each input field was read back by SHA-256 from its stored HiRep binary. Jobs 6079412, 6079415, 6079413 and 6079414 correspond to the four seeds in order. Internal OpenAI Codex reviewer `scope_review` checked the job and file bindings, all direct endpoint intersections, full-cap derivative signs and the mass-dependent conditional covariance, and supplied the interpolation argument.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[matched]: rhmc_ward_matched_endpoints.md
[solver]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/ward.cpp#L181-L212
[curve]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/replay_mass_curve.py
[tube]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/ward_fibers.md
