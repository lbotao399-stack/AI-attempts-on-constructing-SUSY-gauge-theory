# Real topological source in the original massive gauge theory

Use the true positive massive native theory of [the exact sector theorem](massive_logarithmic_sector_rate.md) with no terminal conditioning. Put $V=N^4$, $g_N^2=K/\log N$, and suppose $g_N^2|\log m_N|\to\alpha\ge0$ for its bare positive fine mass $m_N\le1$. Fix an allowed sector density $0<\rho<2/B_0^4$ as in the [original sharp charge-density construction](arbitrary_terminal_charge_density.md). At fixed real $z$, tilt by $e^{zq/g_N^2}$ on $|q|\le\rho V$. In the true massive probability normalization,
$$
 \lim_{N\to\infty}\frac{g_N^2}{V}\log\mathbb E_{m_N,g_N}
     [\mathbf 1_{|q|\le\rho V}e^{zq/g_N^2}]
       =\rho(|z|-8\pi^2-2\alpha)_+ .
$$
After normalizing this tilted law on the window, its charge density $x=q/V$ has a good large-deviation principle at speed $V/g_N^2$ with rate
$$
  (8\pi^2+2\alpha)|x|-zx+\rho(|z|-8\pi^2-2\alpha)_+
      \quad (|x|\le\rho),
$$
and infinite rate outside. For the unrestricted massive moment the limit is zero if $|z|\le8\pi^2+2\alpha$, and its lower limit is strictly positive if $|z|>8\pi^2+2\alpha$. At every fixed positive physical gluino mass the exact threshold is $8\pi^2+2K$ for either native gauge action.

**The original normalization and the two bounds.** On every admissible configuration the original Majorana heat bound after removing just the obligatory mass power gives $\mathcal W(\not D+m_N)\le m_N^{2|q|}e^{CV}$. The Hodge inequality gives $S_g\ge8\pi^2|q|$ and exact Haar probability has mass at most one. The true full massive partition satisfies $|g_N^2\log Z_m|/V\to0$ by the original [sector comparison](massive_logarithmic_sector_rate.md), since $g_N^2|\log g_N|\to0$. Also $|q|/V$ is bounded uniformly even without an imposed cutoff, by $8\pi^2|q|\le S_g\le C V$. Thus on closed subsets of the window the tilted unnormalized expectation has upper logarithmic rate at most the supremum of $zx-(8\pi^2+2\alpha)|x|$ on that closed set. The same upper is zero on the whole unrestricted range at subcritical or critical $z$, with the uniform charge bound absorbing the $o(1)$ in $g_N^2|\log m_N|$ at threshold.

For every $0<|x|\le\rho$ choose the integer charge of that sign with magnitude $\lfloor V|x|\rfloor$. The exact massive sector rate gives the lower value $zx-(8\pi^2+2\alpha)|x|$ on each open neighborhood of this density, with rounding inward at an endpoint. At $x=0$ the actual massive charge-zero sector suffices: $Z_{m,0}\ge e^{-CVm_N^2}Z_0$, and the original Haar lower bound on $Z_0$ and upper bound on $Z_m$ give $g_N^2\log[Z_{m,0}/Z_m]/V\to0$. These inequalities give matching upper and lower logarithmic rates on all relatively open sets and the normalizing limit by taking their supremum over the compact interval. The same lower at any fixed positive density of the sign of $z$ proves the strict positivity of the unrestricted lower limit in the supercritical case. At zero source the expectation is also bounded above by one, as required by the original normalization.
