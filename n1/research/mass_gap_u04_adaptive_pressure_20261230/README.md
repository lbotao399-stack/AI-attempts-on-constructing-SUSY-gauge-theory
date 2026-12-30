# An adaptive two-mass test for spectral pressure of degree sixteen

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · D01.2 and U1.U04/U08/U13 · actual even all-AP adjoint SU(2) overlap. Human operator Li Botao. AI author OpenAI Codex GPT-6 /root. Research under `n1/research/mass_gap_u04_adaptive_pressure_20261230`. Initial main `d85021a1fe4344f06e069443df0526125c2e65bb`. Exact inputs include [the finite-degree proof](../mass_gap_u04_chiral_defect_20261230/README.md) at `49942a5e9f960c2560bf97f7267d6b66828bf15b` and [the positive mass comparison](../mass_gap_u04_positive_resolvent_20261230/README.md) at `a9215e8a6d6aff4ee02d1373efcc92fbc38b61bf`.

## Result in brief

At the physical threshold $b=c a/\beta_N$ the full shifted determinant can ask for more than a second-moment bound needs. We characterize the smaller degree-16 comparison by **a finite table of ordinary event probabilities at paired positive masses**. The original squared mass and the two shifted squared masses form an arithmetic progression. The table depends on one spectral count and one ordinary likelihood per scale. All constants below are independent of lattice size, starting mass and number of scales.

Take $0<m\le1$, $b>0$, $2b^2<1$. Write $N$ for the number of complex lattice slots, $A$ for the original ordered mass-$m$ matrix, $h_i$ for its squared singular values and $g$ for the gauge weight. Let

$$
R(b)=\left(\sum_{|S|\le16} b^{4|S|}\prod_{i\notin S}h_i^2\right)^{1/8},
\qquad
\mathcal R=\frac1{Z_m}\int gR(b)\,dU,
\qquad
S(t)=\sum_i\frac{t^4}{h_i^2+t^4}.
$$

Here $Z_m$ is the original partition function. Each set $S$ in the polynomial indexes slots, including every repeated value. The sum $S(t)$ is the real trace of the positive spectral filter, without any division by four.

1. Choose $J$ with $N b^4\le16\cdot2^Jm^4$. Use $t_j=b\,2^{-j/4}$ for $0\le j\le J$. Select the **first** $j$ with $S(t_j)\le16$. This selects a Borel event at each scale. On it,
   $R(b)\le4^j\rho_2(A,t_j)\le13 R(b)$, where $\rho_2(A,t)=\prod_i(h_i^2+t^4)^{1/8}$.
2. Write $v_j=t_j^2$. Let $s_j^2=m^2+v_j(1-m^2)$ and $u_j^2=m^2+2v_j(1-m^2)$. Subdivide the chosen event by the first $k\in\{0,\ldots,N\}$ with $g p_{u_j}\le2^k g p_{s_j}$. Call the resulting fixed event $E_{jk}$. The same cell is used at both masses.
3. Put $\Omega=\sum_{j,k}4^j\pi_{s_j}(E_{jk})^2/\pi_{u_j}(E_{jk})$, with zero contribution on null cells. Each $\pi_s$ is the original positive link law at $s$, with its own normalization.

Suppose for one real $A_0$ the residual
$|\log(Z_s/Z_m)-A_0(s^2-m^2)|\le C$
holds at $s^2=m^2+v(1-m^2)$ for $0<v\le2b^2$. Then the [two directions](WardAdaptiveEquivalent.lean) give

$$
\mathcal R\le 2 e^{4+3C}\Omega,\qquad
\Omega\le26 e^{2+3C}\mathcal R.
$$

No derivative is needed. [The raw table](WardAdaptiveTable.lean) gives both directions **without** the scalar hypothesis by retaining the restricted totals themselves. This is an equivalence at the same $b$. The full shifted determinant at $b$ never occurs as a required analytical hypothesis.

## Why this matters

The actual mass-$m$ law satisfies $\mathbb E_m S(b)^2\le47\mathcal R$ and, for $m\le b/4$,

$$
\mathbb E_m\nu^2 \le 16(m/b)^2\mathcal R + 4\Pr_m(|\nu|=2).
$$

The [soft-count theorem](WardAdaptiveMeasured.lean) covers all levels. The [index and closed-count applications](WardAdaptiveApply.lean) include the exceptional term and specify the separate divisibility hypothesis for removing it. These are estimates on the same regulated interacting probability.

- [First crossing](crossing.md) gives the subset exchange, binomial comparison and factorial bound.
- [Probability table](probabilities.md) gives the slot inequalities, original densities, null cells, cancellation and physical-scale interpretation.
- [Moment consequences](moments.md) gives the all-order estimate, sharp constant, index application and remaining problem.
- [Two laws with identical scalar partition functions](separation.md) show why the smaller comparison is useful and why its uniformity still needs more information.
- [Replay and audit](replay.md) records all pins, tests and proof boundaries. Lean namespace `XuGap.WardAdaptive`.

**Still open.** A bound for $\Omega$ uniform in the selected interacting sequence is required. The physical input for the bounded scalar residual is stated separately. No new uniform gap, composite-field estimate, ledger update or unconditional lattice theorem follows here.
