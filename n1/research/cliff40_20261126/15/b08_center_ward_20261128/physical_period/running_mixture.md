# Two running endpoint signs under one mass-independent period-45 restriction

Issue 149, B08.3, input `eff738f`. Li Botao, human operator. OpenAI Codex, calculation. Use the two complete period-45 translation orbits at $\beta=4\log45$, centered sink time $15$, and test masses $m_\pm=\pm12/(25\beta)$. The radius-$2^{-70}$ hot and cold gauge tubes, original oriented sea and complete spatial source are those of the [direct endpoint archive](running_time_orbits.md). The sea mass on either tube is positive throughout $|m|\le9/256$ by its Wilson kinetic floor. Here $\theta$ denotes the normalized hot probability at the mass being tested. The physical numerator is $P=s_2\tau_1-s_1\tau_2$ and the fitting determinant is $\widehat\delta=c_1\tau_2-c_2\tau_1$ when the rows are raw. $Z$ denotes the mixed single-history vacuum.

| Mass | Unique zero of $P$ in $10^6\theta$ | $10^{18}P/Z^2$ at $\theta=83/100$ | $10^{18}\widehat\delta/Z^2$ there |
|---|---:|---:|---:|
| $m_-$ | $(845933,845988)$ | $(-4749,-4732)$ | $(-380744,-380714)$ |
| $m_+$ | $(810911,810946)$ | $(1316,1319)$ | $(-65168,-65163)$ |

The [rational replay](replay_running_mixture.py) reads both direct archives, requires all 45 origins at both masses and both starts, enlarges every averaged row by $2^{-43}$ for integration on its tube, then forms the two independent-history products. In hot-to-cold odds $\theta/(1-\theta)$ the numerator polynomial has negative constant and positive leading coefficient, hence precisely one positive simple root. All three Bernstein coefficients of the fitting determinant are strictly negative at both masses, including the sum of the two cross-history terms. Thus the determinant is negative for every $\theta\in[0,1]$ at each endpoint.

**A common prior.** Multiply the weights of the hot and cold tubes by the mass-independent coefficients $w$ and $1$. At either mass the hot-to-cold posterior odds are $w Z_{\rm hot}(m)/Z_{\rm cold}(m)$. Let $r_\pm$ be the two posterior odds at the tabulated zeros. The replay gives
$$
 \frac{780723}{10^6}<\frac{r_+}{r_-}<\frac{781232}{10^6}.
$$
There is a common $w$ with $P(m_-)<0<P(m_+)$ precisely when
$$
 \frac{Z_{\rm hot}(m_+) Z_{\rm cold}(m_-)}
      {Z_{\rm cold}(m_+) Z_{\rm hot}(m_-)}>\frac{r_+}{r_-}.
$$
For the opposite strict inequality there is a common $w$ with the reversed endpoint signs. This is division of the two critical prior odds $r_\pm Z_{\rm cold}(m_\pm)/Z_{\rm hot}(m_\pm)$. At equality those particular tube weights give coincident prior thresholds. The direct rows determine $r_\pm$ within the bounds above. They do not determine the vacuum ratio in this inequality.

**A regular mass zero on the same two open tubes.** There exists a single positive mass-independent weighting on the hot and cold tubes giving opposite endpoint signs and an interior simple numerator zero with nonzero fitting determinant. The weights on each tube may be constant up to an arbitrarily small smooth perturbation of their relative density. The orientation for the actual two constant priors is subject to the vacuum-ratio test above.

Indeed choose $w$ equal to the critical prior odds at $m_-$. At that endpoint the two pure numerators have opposite signs, so the derivative of the numerator with respect to $w$ is nonzero. In particular the mixed $S$ and $T$ cannot both vanish there. If $P(m_+)\ne0$, moving $w$ slightly gives opposite endpoint signs. If $P(m_+)=0$, its own simple crossing likewise implies $(S,T)\ne(0,0)$ there. By the [independent response calculation](two_mass_ward_response.md), a smooth change compactly supported inside the cold tube varies all twelve raw row coordinates independently in a neighborhood of their current values. Here the positive bump only needs gauge and spacetime translation invariance: omitting center averaging preserves the same invertible Gram argument on the cold open set. The change is taken small enough to keep its density positive. In particular the two endpoint numerators can be given opposite strict signs, since the differential of $s_2\tau_1-s_1\tau_2$ is nonzero at both endpoint row vectors in this case. Both endpoint determinants stay strictly negative.

It remains to justify admissibility between these endpoints. At each bare mass in their compact interval, the one-mass six-row calculation supplies six smooth gauge-weight directions inside the cold tube whose integrated response matrix is invertible. Invertibility persists on a mass neighborhood by continuity. Use a finite cover and allow the coefficients of its finite union of directions to vary in a sufficiently small open ball. At each mass the map from those coefficients to $(C,T,S)$ is onto at the derivative level, with raw rows analytic in mass. The already strict endpoint signs persist throughout the ball.

In six row coordinates the common-zero set of $P$ and $\widehat\delta$ consists of the stratum $T=0$ (codimension two), and, at $T\ne0$, the two independent equations $S\parallel T$, $C\parallel T$ (codimension two). The preimage of either stratum with mass and coefficients allowed has dimension at most the number of coefficients minus one, by the implicit function theorem. Its projection to coefficient space has measure zero, using countably many smooth charts. Outside these projections every numerator zero has a nonzero fitting determinant. On $T\ne0$, $P=0$ is a smooth hypersurface. Critical values of its projection along the mass coordinate have measure zero by Sard's theorem: at a zero that projection has full derivative rank exactly when $\partial_m P\ne0$, since the derivative in the weight coefficients already covers the $S$ directions. Choose any coefficients in the ball outside these null sets and apply continuity between the two opposite endpoint signs. The same fixed positive weight and the same two independent thermal histories then give a simple regular mass zero. The support stays on the measured tubes. These running endpoints lie outside the original narrow mass cap at period 45; the construction supplies neither its location inside that cap nor an unrestricted sign.

Run `python3 -B replay_running_mixture.py` in this directory. The field identifiers, lack of link-buffer hashes and independent endpoint residual checks are documented with the [source archive](running_time_orbits.md).

The [vacuum mass quadrature](vacuum_odds_quadrature.md) reduces this common-prior comparison to traces on the two anchor fields, with a separate deterministic error bound for arbitrary common observation of the vacuum.
