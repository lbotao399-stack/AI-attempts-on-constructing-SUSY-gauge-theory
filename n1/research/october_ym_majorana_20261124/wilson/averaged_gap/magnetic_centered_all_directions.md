# The missing magnetic direction in the original centered Ward columns

Use the unnormalized two-spin readouts $s(U),\tau(U)$ of the original centered temporal supercurrent and mixing current on one history, with the complete fixed-point clover probe and the spatially summed sink. Their original Wilson integral uses $dW$, and $Z_N>0$ is the signed physical thermal partition. The result below is at $t=N/3$, for $3\mid N$ sufficiently large, fixed $K_0>0$ and precisely the October forest interval
$$
 g_N^2=K_0/\log N,\qquad \beta=4/g_N^2,\qquad
 \max(-1/2592,-3g_N^2/25)\le m\le1/2592.
$$
There exist $C,R>1$ and $c>0$ independent of $N,m$ such that
$$
 \frac1{Z_N}\int\|s+\tau\|\,dW
 \ \ge\ c(1+\beta)^{-5}\beta^{-2}R^{-t},                              \tag{1}
$$
and, uniformly for all real coefficients $a,b$,
$$
 \frac1{Z_N}\int\|a s+b\tau\|\,dW
 \ \ge\ c N^{-3}(1+\beta)^{-82}
 C^{-1-\max(t+1,N-t-1)}\sqrt{a^2+b^2}.                               \tag{2}
$$

**Signed input.** For the magnetic row $\chi^B$, let $G_{BB}(t)$ be its physical selfcorrelation in the normalization of $c_2$. The centered difference is $\partial_0^c f(t)=[f(t+1)-f(t-1)]/2$. On the interval above the integrated magnetic response has the strict sign and lower magnitude $-\partial_0^cG_{BB}(t)\ge c\beta^{-2}R^{-t}$. In the folded positive spectral measure a band $\eta/\beta\le E\le\log R$ retains at least $c\beta^{-1}R^{-t}$ of the selfcorrelation; the derivative inserts $\sinh(E)\tanh(NE/6)\ge c'/\beta$ on that band and is nonnegative after reversal on its complement. Translation invariance identifies the two spatial sums divided by the spatial volume with the fixed source and one full sink sum under the gauge integral. [Pinned PR 207, equation (4), blob `f82dd6c9877523498b94dd949217206a578f4c29`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/ward_spin_readouts.md) · [Independent review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/forest_current_columns_scope.md)

**Matching the probe.** In the [original current dictionary](../signed_window/critical_mass_projected_ward_slope_window.md), $aS_0+bT_0=\gamma_0[a\chi^B+(b-a)\chi^E]$. Left multiplication by $\gamma_0$ interchanges the two traced spin readouts. At $a=b=1$ the sink is already entirely magnetic. In the full source probe extract each of its twelve magnetic leaves via one private outer bond and sum them. Each extraction is half of the difference with that bond's center sign reversed. It preserves the complete gluino cofactor and the spatially summed centered sink. The [degree-five antipodal comparison (3)](center_star_polynomial_cost.md) bounds each extracted first moment by $C(1+\beta)^5$ times the original one. The signed first component of the sum of these twelve extracted vectors integrates to $Z_N\partial_0^cG_{BB}(t)$ by the spin swap. Its modulus is bounded by the sum of their integrated norms. This proves (1).

More generally, put $d=\sqrt{a^2+(b-a)^2}>0$. When $|b-a|/d\le N^{-3/2}/\beta$, extract the normalized source $[a\chi^B+(b-a)\chi^E]/d$ by summing all 24 individual leaf differences with the indicated real weights. The resulting signed first component is $d$ times the centered derivative of that unit mixture's selfcorrelation, times $Z_N$. Equation (4) of the pinned source includes exactly these almost magnetic unit mixtures. Thus the right side of (1) gains a factor $d$ throughout this cone.

**Every pair of current coefficients.** For arbitrary $a,b$ extract a magnetic source leaf and one spatial magnetic sink face on either centered neighbor. The source extraction still uses one private bond. At a vertex of the sink face the product of signs on its two perpendicular incident bonds selects just that geometric plaquette. Its four corner terms all occur on the same neighbor, with the same centered sign. No temporal face contains this pair of bonds. There are $6N^3$ distinct magnetic sink faces on the two neighbors combined. Summation over them and the twelve magnetic source leaves reconstructs the entire magnetic-source, magnetic-sink derivative with coefficient $a$, hence signed first component $a Z_N\partial_0^cG_{BB}(t)$. Every three-bond extraction costs $C(1+\beta)^{15}$ in first moment. Consequently
$$
 \frac1{Z_N}\int\|a s+b\tau\|\,dW
 \ \ge\ c |a|N^{-3}(1+\beta)^{-15}\beta^{-2}R^{-t}.                 \tag{3}
$$
The [spatial-square estimate](spatial_sum_point_propagator.md) in the same normalization gives a second lower bound $c|b-a|N^{-3}(1+\beta)^{-82} C^{-1-\max(t+1,N-t-1)}$, since $\int|\operatorname{Pf}(CD_m)|dW\ge Z_N$. Both estimates hold for each $a,b$. Enlarge $C$ to include $R$ and use $a^2+b^2\le5\max(|a|,|b-a|)^2$ to obtain (2). [Periodic source and centered-face replay](check_magnetic_current_projection.py)

**Two independent histories.** Write $L$ for the coefficient of $\sqrt{a^2+b^2}$ on the right of (2). For a fixed history $U$ and spin readout $i=1,2$, apply (2) on an independent history $V$ to the real pair $(-\tau_i(U),s_i(U))$. The sum of the absolute values of the two components dominates their Euclidean norm. Integrate in $U$, sum over $i$ and apply (2) once more with $(a,b)=(1,0)$. This yields
$$
 \frac1{Z_N^2}\iint
 \sum_{i,j\;\mathrm{spin\ readouts}}
 |s_i(U)\tau_j(V)-\tau_i(U)s_j(V)|\,dW(U)dW(V)\ge L^2 .
$$
The physical numerator selects specified spin readouts and adds their signed terms. Its integrated sign remains open.
