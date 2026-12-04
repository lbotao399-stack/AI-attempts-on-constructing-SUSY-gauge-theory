# The archived thermal starts miss a signed Wilson-energy response

Wilson–Majorana B08, [Issue 15][issue]. At the lower mass $m=-1/2592$, the actual signed theory and the archived thermal starts have opposite signs for all sufficiently high Wilson-energy insertions at $N=36,42$ and $\beta=4\log N$. The comparison below also gives a specified test with exact answer zero and a strict numerical discrepancy at each period.

In each original history let $E$ be the sum of the $6V$ fundamental Wilson plaquette deficits with $V=N^4$. Use the original four-leaf clover at time separation $N/3$. The two independent histories use the same nonnegative weight $f(E)$, and each is normalized by its own reweighted signed vacuum. At even $N$ the one-history center reversal sends $E$ to $12V-E$ while preserving both the vacuum and the two-clover marks. The one-history version of [the moment calculation, eq. (1)](ward_stiffness_transitions.md) therefore gives, with $p_O,p_m$ the unnormalized row and vacuum,
$$
 \lim_{k\to\infty} k\,
 \frac{\int E^k e^{-\beta E}p_O\,dU}
      {\int E^k e^{-\beta E}p_m\,dU}
 =4(12V)c_O^0(m).
$$
Indeed the row and vacuum Laplace powers in [the energy densities](ward_action_shells.md) differ by one, their log powers both equal one, and their Laplace coefficients are $4A_N c_O^0$ and $A_N>0$. The vacuum moment is eventually positive. Taking the determinant of the normalized columns, $k^2$ times the true numerator with $f(E)=E^k$ tends to $16(12V)^2P^{(0)}(m)$. Its sign is positive at $36$ and negative at $42$ by the compact interval calculation. These are two independent reweightings. A common weight of the total energy has the separate power law in the stiffness calculation.

## All nondecreasing weights on the recorded energies

Take the recorded lower-mass starts at these periods, initially giving equal weight to each saved field. Use the decimal one-history Wilson energy in the origin-zero conversion header and the four-origin mean row on that field. All recorded spatial-floor certificates exceed $1/100$, so every sampled field has positive Pfaffian orientation. The archived row intervals include the solver error. The comparison uses the energies as printed; equality of the physical-volume expectation to an average of the starts is a separate statistical question. [Input simulations and row definitions][archive]

For each common nonnegative nondecreasing $f$ of nonzero empirical mean, the **normalized** empirical numerator lies between the endpoints in the first two rows below. The other rows allow a nondecreasing function of the **sum** of the two recorded energies. Distinct-seed pairs exclude all pairs from the same Markov chain. Endpoints are in the original measured numerator units multiplied by $10^{18}$.

| Weight and sampling | $N$ | Fields | Tail pairs or cumulative tails | Lower | Upper |
|---|---:|---:|---:|---:|---:|
| Independent $f$ in each history | 36 | 64 | 2080 | $-56246422$ | $-11660942$ |
| Independent $f$ in each history | 42 | 6 | 21 | $277054$ | $2389400$ |
| Total energy, product of empirical laws | 36 | 64 | 2080 | $-47954615$ | $-11660921$ |
| Total energy, distinct seeds | 36 | 64 | 1792 | $-47261375$ | $-10055901$ |
| Total energy, product of empirical laws | 42 | 6 | 21 | $277054$ | $1735925$ |
| Total energy, distinct seeds | 42 | 6 | 15 | $42043$ | $2052244$ |

**Verification.** Sort the fields by decreasing $E$. On a finite ordered set a nonnegative nondecreasing function of $E$ is a nonnegative sum of indicators of upper tails, by subtracting adjacent values. Its normalized one-history law is consequently a convex combination of the uniform laws on these tails. For the two-history determinant use the symmetric mean of both orders of each pair of tails. The convex coefficients are the products of the one-history mixture coefficients, doubled for unequal tails. The first two rows enclose every one of these symmetrized determinants using the recorded interval on each current component. For a weight on the total energy sort the unordered field pairs by that energy, with multiplicity two off the diagonal. Every normalized reweighting is a convex combination of their upper-tail means. The printed total energies in each set differ by more than $10^{-5}$; perturbing every one-history energy by less than $10^{-5}/4$ preserves their ordering. All 70 configuration digests were checked against the archived records. [Exact replay](verify_ward_recorded_energy.py)

In particular the independent $E^k$ reweighting has the opposite sign to the original current for all sufficiently large $k$ at both periods. There is also a test with no unknown order threshold. Take $f(E)=e^{\beta E}$ independently. The original weighted numerator vanishes exactly: both Wilson factors cancel, and link-center integration annihilates each original separated two-leaf row at Haar stiffness. The reweighted vacuum is positive by the original thermal bound $Z_{m,0}\ge(1+m)^{6V}$ (or its limit from positive stiffness). The archived prediction at 36 consequently misses the normalized exact answer by at least $11660942/10^{18}$ in absolute value; at 42 the discrepancy is at least $277054/10^{18}$. The bounds apply without evaluating the large exponentials. This evaluates a reweighting test of the saved histories. The physical numerator with $f=1$ on the unrestricted Wilson–Majorana law remains unknown. [Original thermal comparison, eqs. (5)–(7)][vacuum] · [Haar center cancellation][haar]

## Which center average restores the Haar cancellation

First adjoin the global center-reflected image of every recorded field at these even periods, with the two images in each orbit weighted in the original Wilson proportion. The energies in an orbit are $e,12V-e$ and its Markov-chain row is identical on both: both separated clovers change sign, while the adjoint Wilson operator and its oriented cofactor are unchanged. Each recorded $e$ is less than $6V$. For $f(E)=e^{\beta E}$ the effective weight of the original record after orbit averaging is
$$
 \frac{2}{e^{-\beta e}+e^{-\beta(12V-e)}} .
$$
It increases on this recorded interval. The first two bounds in the table still apply. For $f(E)=E^k$ as $k\to\infty$, the largest augmented energy belongs uniquely to the mirror of the field with the smallest recorded action. The limit of the two-history numerator is its single-field determinant, in the intervals $[-29394,-29360]/10^{18}$ at 36 and $[39752,39836]/10^{18}$ at 42. Thus the global center correction still gives the wrong high-order signs.

The independent **local** link-center averages at the two ends restore the exact four vanishing Haar moments before sampling the remaining links. Expand a one-history row in its original clover leaf pairs. Choose one edge of each selected leaf. At these clocks no plaquette contains both chosen edges and each chosen edge meets only its own marked leaf of the pair. Negating either edge preserves the adjoint cofactor and reverses the sign of that leaf. Write $R$ for this full signed leaf-pair row on the starting lifts, $H_1,H_2$ for the two oriented sums of the six incident half-traces, and $E_0$ for the average action over the four flips. The two signs $z,w$ give action $E_0-zH_1-wH_2$. At test stiffness $\lambda$ the Haar orbit average of the raw row is exactly
$$
 \frac14\sum_{\substack{z,w=\pm1\\{\rm link\ center\ signs}}}
     zw R\,e^{-\lambda(E_0-zH_1-wH_2)}
 =R\,e^{-\lambda E_0}\sinh(\lambda H_1)\sinh(\lambda H_2).
$$
This has a double zero at $\lambda=0$ for every fixed input field. Use a separate pair of signs in the other independent history: the determinant and its first three stiffness derivatives then vanish at zero on every pair of input fields. Summing the original leaf terms retains both spin projections and all centered clocks. Haar invariance proves equality with the original integrated row at every $\lambda$, including $\lambda=\beta$. This implements the exact signed null test using the two local staples and the separated leaf cofactors. The archived projected rows alone do not record these inputs. The unrestricted sign at the running stiffness still requires the integral of the remaining signed row. [Conditional center-link integration][local]

[local]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/regular_reference_ward_moments.md
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[archive]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/rhmc_ward_start_mixtures.md
[vacuum]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/refining_original_ward/inputs/wilson_mass_normalization.md
[haar]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/strong_stiffness_ward_haar.md
