# A regular zero-mass Ward fit arbitrarily close to a prescribed coupling sequence

Issue #305, B08/C14/C16. Li Botao (operator), OpenAI Codex (derivation). Use the exact untwisted massless adjoint-overlap action, source ordering and normalization. For each permitted period $N=6,12,\ldots$ prescribe any finite inverse coupling $\bar\beta_N>0$, any positive allowed change of coupling, and optionally a bound on the coefficient norm of the physical source tests at that cutoff. There is one sequence within all these prescribed changes on which both original Ward readings are nonzero and the fitted bare Ward mass is exactly zero. The normalized complete source vectors of the two sequences can simultaneously be made arbitrarily close, including on vacuum-null gauge fields.

## Reweighting the full measure

Remove the same field-independent Wilson exponential from the numerator and denominator. The coupling-dependent factor is then $e^{-\beta S_W/4}$, with $0\le S_W/4\le L_N=N^4/4800$ on the collar by [the full energy bound](ward_mass_equal_action.md). Let $I(U)$ be the undivided, possibly complex, fixed-field Berezin coefficient of any source with coefficients frozen at this cutoff. Let $d\mu_\beta$ denote the gauge factor after removal of the common exponential, and use $Z_0(\beta)$ for the vacuum integral with the same factor removed. For $0\le\delta\le d_N$ the vacuum ratio is the expectation of $e^{-\delta S_W/4}$ in the positive normalized massless vacuum gauge law, hence belongs to $[e^{-d_N L_N},1]$. The change in normalized insertion is exactly
$$
 \int \frac{d\mu_{\bar\beta_N}}{Z_0(\bar\beta_N)}
 I(U)\left[
  \frac{e^{-\delta S_W/4}Z_0(\bar\beta_N)}{Z_0(\bar\beta_N+\delta)}-1
 \right].
$$
The bracket has modulus at most $e^{d_N L_N}-1$. Absolute integration thus bounds the change even when the vacuum Pfaffian vanishes pointwise. For *any* nonnegative fixed-field numerator its normalized values at the two couplings differ by multiplicative factors in $[e^{-d_NL_N},e^{d_NL_N}]$; this holds also for a zero integral. In particular the entire positive terminal top-word criterion transfers if $\sup_N d_N L_N<\infty$, and so does its filtered version at any fixed physical spectral window. [Original fixed-resolution criterion](terminal_normalization_equivalence.md) · [Complete low-spectrum comparison, PR #329](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/329).

Write $C_N$ for the explicit upper bound in [the microscopic full-density estimate, §5](raw_full_density.md) at $\bar\beta_N$. It bounds the Haar integral of the Hilbert norm of the full raw complementary-minor vector divided by the original vacuum. The field-independent removed factor cancels in this bound. If each tested gauge-dependent coefficient tensor has supremum dual norm at most $M_N\ge1$, the change of *every* reading in that ball is bounded by $(e^{d_N L_N}-1)C_N M_N$. Take the smaller of the requested positive width and
$$
 \frac{1}{L_N}\log\!\left(1+\frac{2^{-N}}{C_N M_N}\right)
$$
as $d_N$. The error is at most $2^{-N}$ at every permitted cutoff. This also applies to a finite family of reflected products at its actual physical normalization. For source definitions recalibrated at the new coupling one must additionally control the change in those coefficients. A terminal physical source is tested by its full fine representative, including the blocking contacts.

## Simultaneous Ward regularity

For each fixed $N$ the undivided massless readings $\widehat c_2$ and $\widehat\tau_1$ extend to entire nonidentically zero functions of $\beta$, by [the interacting compact residue](ward_mass_compact_residue.md). In $0<\xi<1$ the zero set of their product at $\beta=\bar\beta_N+\xi d_N$ is discrete since $d_N>0$. Excluding the union over the countably many periods gives a common $\xi$ for which
$$
 \beta_N=\bar\beta_N+\xi d_N,\qquad
 \delta_N(0)=-c_{2,N}(0)\tau_{1,N}(0)\ne0,\qquad
 \mathfrak m_N(0)=0 .
$$
Here $\delta_N(0)$ is the determinant of the original two-spin Ward fit. The last equality follows from its separately proved axial numerator identity. For computable inputs, one can choose a computable $\xi$: in the current nontrivial rational subinterval of $(0,1)$ dovetail rational point and precision tests using [the complete integral cubature](ward_mass_calibrated_domains.md). A nonzero evaluation eventually has a certified margin. Bound its variation by integrating $d_N S_W/4$ times the two absolute cofactor bounds from the energy note. Retain a positive-width closed rational subinterval inside that certified neighborhood with length at most $2^{-N}$. Repeat for the next period. Earlier margins persist; the effective nested intervals specify one such $\xi$. No complexity bound is needed for the termination argument. For arbitrary real inputs the countable-exclusion statement alone suffices.

## Matching the leading physical logarithm

The [original C09 overlap subtraction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9b6e980b75ff8cc95e2fecec01ebc6441101f8c0/n1/research/openai_november_reproduction_20261201/overlap/C09_ACTUAL_RETAINED_SCHUR_LOG_SUBTRACTION.md) contributes $-6(4\pi)^{-2}\log(1/(a^2\mu^2))$ to the inverse coupling in the [classical normalization](../../joint_one_loop.md). At $a=\ell/N$, fixed physical length $\ell$ and subtraction scale $\mu$, cancellation of the leading logarithm in a bounded renormalized inverse coupling requires, **if the remainder in this matching is sublinear in $\log N$ on the actual sequence**,
$$
 \lim_{N\to\infty}\frac{1/g_N^2}{\log N}=\frac{3}{4\pi^2},
 \qquad
 \lim_{N\to\infty}\frac{\beta_N}{\log N}=\frac{3}{\pi^2}.
$$
Indeed $\beta_N=4/g_N^2$ and $\log(1/(a^2\mu^2))=2\log N-2\log(\ell\mu)$. The earlier bare Ward family has $1/g_N^2=(\log N)/K_0$ with $1\le K_0\le2$. Its inverse-coupling slope is at least $1/2>3/(4\pi^2)$. Under the same remainder hypothesis it cannot yield a bounded inverse coupling at that physical scale. The one-loop coefficient by itself supplies no such uniform remainder theorem.

Instead prescribe any positive $\bar\beta_N$ with leading term $(3/\pi^2)\log N$ and the desired subleading terms. The construction above gives an actual regular zero-mass Ward family at that leading coefficient. For example one can prescribe $d_N\le e^{-N^2}$ in addition to the full source-vector tolerance, so the change is smaller than every inverse power of $N$. Any fixed-scale observable already converging on the prescribed sequence keeps its limit when its physical norm is included in $M_N$. These estimates leave open the nonperturbative matching of the coupling and the original hierarchy on that prescribed sequence. Exact equality to a preassigned finite-cutoff terminal coupling would require its own proof.

Signed by OpenAI Codex.
