# The signed electric row and the high-energy error at the prescribed coupling

Independent scientific examination for issue 149, November 30, 2026. Take $3\mid N$, $t=N/3$, $V=N^3$, and $\beta=4\log N/K_0$ for fixed $K_0>0$. Write $c_2=c_2(t)$, $G_+=-\partial_0^cc_2$, and $A+C=-\tau_1$ in the original full four-output law. The magnetic budget in the complete shifted square gives, uniformly on $|m|\le1/2592$,
$$
 A+C>-\frac{26}{25(1+m)t\beta}
 \left[150+\frac{3(N+1)}{V(N-1)}\log(1/\lambda_0)\right].              \tag{1}
$$
Here $\lambda_0$ is the one-link Wilson integral of the [thermal magnetic norm estimate, (6)](ordered_magnetic_norm.md); the bracket is bounded along each fixed running family. The size of the possible negative part is therefore at most $C/(N\log N)$ in the original physical normalization.

There is also a two-sided estimate on the original **signed** numerator and determinant. Retain transitions with $E=|\log(r/s)|\le L\log N$ in each original row and perform the two products with their independent physical histories. Write $P_{\le L},\widehat\delta_{\le L}$ for the resulting original unnormalized numerator and determinant. In particular all equal eigenvalues, all momentum labels, both temporal arcs and full electric vertices are retained on the indicated band. Then
$$
 \limsup_{N\to\infty}\frac1{N\log N}
 \log\sup_m\frac{|P-P_{\le L}|+|\widehat\delta-\widehat\delta_{\le L}|}
 {(Z_Nc_2)^2}\ \le\ \frac32R-\frac L3 ,
 \quad
 R=\begin{cases}18,&|m|\le1/2592,\\
 6,&\max(-1/2592,-3g_N^2/25)\le m\le1/2592 .\end{cases}                 \tag{2}
$$
Thus $L=84$ on the full cap or $L=30$ on the October forest interval gives error rate at most $-1$. The retained signed terms require their actual spectral matrix elements. Equations (1)–(2) furnish neither their signs nor an interacting root.

## The complete magnetic price at the two arcs

[PR #238, (7)–(10)][p238] gives the exact four-spin sum of the magnetic middle-vertex square in either coherent order. The derivative Gram on an unordered pair is positive, and completing the square of $\chi^E+\chi^B/2$ leaves minus one quarter of the magnetic derivative norm. [PR #239, (16)–(23)][p239] bounds that norm on a band by half the supremum of
$$
 \frac{2\sinh E\sinh(tE/2)}{\cosh(3tE/2)}
$$
times the vacuum expectation of the square divided by $V$. Indeed allocating the factor $r^N+s^N$ to that square counts every off-diagonal orientation exactly once. The inclusion of its equal-eigenvalue terms only increases this upper bound. PR #239 bounds this expectation divided by $V$ by $24/(1+m)$. The proof of [PR #207's thermal estimate, (5)–(6)](ordered_magnetic_norm.md) bounds **the same expectation** by $16[150+3(N+1)\log(1/\lambda_0)/(V(N-1))]/[(1+m)\beta]$. This uses the unmarked positive transfer trace in the original signed Wilson–Majorana law. A bound only on the separated magnetic correlator would not suffice here.

Use the smaller of these two prices and multiply it by $13/(50t)$; denote the result by $b_N$. The exact scalar supremum in PR #239 is strictly less than $13/(25t)$ for $t\ge12$. Thus the magnetic derivative norm is less than $b_N$. Substitution in the shifted-square identity gives (1). Moreover the real derivative Gram gives the two-sided inequality
$$
 |(A+C)-G_+|^2\le G_+[-\partial_0^c\langle\chi^B,\chi^B\rangle_t]
 < G_+ b_N .
$$
It follows by writing the electric row as the full-current derivative norm minus the magnetic–full mixed derivative. Together with the shifted square this gives the lower bound $\max\{-b_N/4,\,G_+-\sqrt{G_+ b_N}\}$ and the upper bound $G_++\sqrt{G_+ b_N}$. These are also bounds, after division by $G_+>0$, on $\widehat\delta/(Z_N^2 W)$ on the original numerator-zero set, with the common normalization of [PR #238][p238]. A positive lower bound there still needs a quantitative comparison with the actual $G_+$.

## Moving the energy cutoff to a logarithmic scale

For any real electric–magnetic combination of bounded coefficients, the folded ordinary norm has nonnegative contributions proportional to $\cosh[(N/2-s)E]$ at separation $s$. For $0<s<t$, $v=N/2-t\ge0$,
$$
 e^{(t-s)E}\cosh(vE)\le2\cosh[(v+t-s)E],\qquad E\ge0 .                 \tag{3}
$$
Every derivative in the [full signed longitudinal rows, (2)–(4)][long] uses either $\sinh E\sinh(vE)$ or $\sinh E\cosh(vE)$, with the complete inner products and the norm-one spin matrix $\gamma_0$. Their absolute integrands are bounded by the folded ordinary pairing of the two mark norms times $e^E$. The same bound also covers the ordinary spin readouts. Apply (3) at $s=\epsilon N$ for any fixed $0<\epsilon<1/3$ and use Cauchy–Schwarz on the source coefficients. On $E>L\log N$ each one-row absolute tail costs at most a polynomial in $N$ times $\exp[-(t-\epsilon N-1)L\log N]$. Indeed [the Schatten estimate at interior separation](../electric_magnetic_gram.md#centered-time-differences-relative-to-the-complete-current) bounds $c_2(\epsilon N)$ by $C_\epsilon V(1+V)^8$. The magnetic ordinary norm is bounded at the same separation by the vacuum budget above, and the electric row is the difference between the complete and magnetic rows. Thus the same polynomial bound holds for any of the required marks, including the shifted one. Letting $\epsilon\downarrow0$ after the large-period limit gives absolute tail rate $-L/3$.

For example the complete-current derivative tail, or the shifted-source derivative tail, divided by the original $c_2(t)$ has upper rate $R-L/3$ by the [actual current floors](forest_current_columns.md). This replaces the order $N^3\log\beta$ effective high threshold of the two-gap moment estimate with a logarithmic threshold for this positive-coupling family. Equal energies and the unresolved lower portion of the spectrum stay in the retained rows.

## Independent histories at the original denominator

The actual complete-current lower estimate is $-\log c_2(t)\le (R+o(1))N\log N$ uniformly on each stated mass range. Its folded positive spectral representation makes $\log c_2(s)$ convex in $s$. For $k=1,2$, interpolate between $s=\epsilon N$ and $t$:
$$
 \log\frac{c_2(t-k)}{c_2(t)}
 \le\frac{k}{t-\epsilon N}\log\frac{c_2(\epsilon N)}{c_2(t)}
 \le O(\log N).
$$
Equation (3) therefore bounds the complete-current squared exponential moment with $e^{2E}$ at $t$ by $2c_2(t-2)\le N^{C}c_2(t)$. With the same argument at $k=1$, the ordinary and differentiated pure current rows, including $c_1$ with its spin matrix, have absolute value at most $N^C c_2(t)$. The two mixed electric rows satisfy $|\tau_1|+|\tau_2|\le N^C\sqrt{c_2(t)}$: place the squared derivative weight on the complete-current side of Cauchy–Schwarz and use the polynomial ordinary electric norm on the other side. All these *absolute-integrand* bounds also hold after the energy restriction. Since $c_2(t)$ itself is polynomially bounded, each row needed in a product costs at most $N^C\sqrt{c_2(t)}$.

Use the exact two independent products $P/Z_N^2=(\partial_0^cc_1)\tau_1-(\partial_0^cc_2)\tau_2$ and $\widehat\delta/Z_N^2=c_1\tau_2-c_2\tau_1$. The same identities hold on the retained set by linearity of the marks and of the time difference on each pair. Telescoping each product puts one tail against one unrestricted or retained factor. After division by the original $c_2(t)^2$ that costs the absolute one-row tail times $N^C c_2(t)^{-3/2}$. This proves (2). Each trace keeps both orders, the original signed partition and its independent momentum sum. A signed determinant above this absolute error floor and a small numerator-to-determinant ratio would still have to be proved on the retained physical transitions.

The adjacent [exact checker](check_running_shifted_rows.py) replays the two-arc inequality, Gram completion, signed cancellation, telescoping and numerical constants. Derived from positive-coupling sources independently of the PR #238/#239 authors, OpenAI Codex for Li Botao, November 30, 2026.

[p238]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d2523fc3f19e31023578dde473d782831036443c/n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md
[p239]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd7e11c123c06a6d04a54d472648f33054741565/n1/research/cliff40_20261126/15/b08_bv_two_gap_20261129/bands/complete_actual_two_gap_bounds.md
[long]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/68306a29bb3d471f80a9a26ea6eef71748582087/n1/research/cliff40_20261126/15/b08_bv_longitudinal_20261130/spectral/complete_longitudinal_spectral_covariance.md
