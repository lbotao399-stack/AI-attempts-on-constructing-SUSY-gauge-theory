# Independent review of canonical spacetime tests at the negative running endpoint

Issue 149. OpenAI Codex independently reviewed the [physical smearing calculation](physical_majorana_smearing.md) for Li Botao at project input `b788551152ec8cf83ed6ff660dcc308b465129cb`. Take the original thermal Wilson–Majorana measure at $m=-12/(25\beta)$, $\beta=4\log N/K_0$ with $K_0>0$ fixed and $3\mid N$, and physical side $\ell>0$ at spacing $a=\ell/N$. In the [E07 convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_local/cubic/sources/e07_inventory.md), $\lambda_{\rm cell}=a^{3/2}\lambda$. For the spin-color test row $f_i$ and a unitary adjoint path transport $U_x$ at each site, the coefficients of the physical smear are therefore
$$
 a^4\sum_{x\;\mathrm{sites}} f_i(ax)U_x\,a^{-3/2}\lambda_{\rm cell}(x)
 =\sum_{x\;\mathrm{sites}}\ell_i(x)\lambda_{\rm cell}(x),\qquad
 \|\ell_i\|_2^2=a^5\sum_{x\;\mathrm{sites}}|f_i(ax)|^2=a\|f_i\|_{a,2}^2,
 \quad \|f_i\|_{a,2}^2=a^4\sum_{x\;\mathrm{sites}}|f_i(ax)|^2.
$$
The equality holds on each history, including for measurable field-dependent unitary paths. The physical Berezin pairing retains its transpose. The norm uses the Hermitian inner product. [Earlier physical slice and time smearing, (10)–(13)](../../stage35_20261124/sources/physical_resolution_transfer_bound.md)

For $2k$ external tests let $Z_I(J)$ be the undivided fine coefficient integrated with the clover sources $J$ in units of the original signed vacuum. Use the [joint Majorana estimate (1)](joint_majorana_clover_sources.md) with its positive gauge-invariant supremum over unit rows of the prescribed supports. This dominates each transported row after removal of its norm before any Haar rotation. The local source exponent and the signed normalization are therefore exactly those of the [joint-depth budget (2)](joint_depth_clover_budgets.md). With its source norm $\|J\|_*$ and $C_*=2+6\log 2$,
$$
 |Z_I(J)|\le(1+Ce^{-c_0\beta^2})e^{C_*\|J\|_*^2}
      (K\sqrt{a\beta})^{2k}\prod_{i\in I\;\mathrm{tests}}\|f_i\|_{a,2},
 \qquad a\beta=\frac{4\ell\log N}{K_0N}\longrightarrow0 .
$$
This proves vanishing for bounded physical test norms and bounded $\|J\|_*$. For Grassmann radii $r_i$ assume $\sum_{i\;\mathrm{tests}}r_i\|f_i\|_{a,2}\le B$ uniformly. On $C_*\|J\|_*^2\le1/25$, let $Y=\mathcal Z(J,\xi)/Z(J)-1$ as in the joint Majorana estimate. Its exterior norm obeys
$$
 \|Y\|_r\le\frac{2e^{1/25}}{1-e/10}\,[\cosh(KB\sqrt{a\beta})-1]\longrightarrow0,
 \qquad
 \|\log\mathcal Z(J,\xi)-\log Z(J)\|_r\le-\log(1-\|Y\|_r)\longrightarrow0.
$$
The scalar term $\log Z(J)$ is evaluated at the same cutoff. Its continuum limit is a separate question.

If the same scalar $w_N$ multiplies each of two tested fields and their renormalized coefficient has a nonzero limit, the two-row inequality requires $\liminf_N |w_N|\sqrt{a\beta}>0$. For tests on temporal sheet families with periodic separation $t_N$ fine steps, the odd–odd estimate strengthens the necessary condition to
$$
 \liminf_N |w_N|\sqrt{a\beta}\,(1+c/\beta)^{-t_N/2}>0,
 \qquad 0<c<29/100 .
$$
For $t_N\ge\delta/a$ with fixed physical $\delta>0$, every polynomially bounded $w_N$ gives zero, since $\log(1+c/\beta)\ge c/(\beta+c)$. A nonzero subsequential limit only imposes the corresponding bound on that subsequence. The signed Ward mass still requires tuning. The earlier [separated source bound](../wilson/averaged_gap/funded_separated_sources.md) treats its funded mass range, and the [massless free hierarchy](../wilson/mass_root/simultaneous_free_hierarchy.md) uses $g\le\exp[-\exp(N^5)]$ and $|m|\le M/N^4$.
