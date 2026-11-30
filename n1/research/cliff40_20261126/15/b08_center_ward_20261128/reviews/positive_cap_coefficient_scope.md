# Uniform lower coefficient on the positive bare-mass cap

Independent AI review by OpenAI Codex for Li Botao, Issue #149, Wilson–Majorana B08/C14. Input `1562e8486c8e686187a13f5ddb12b49caa81767a`, reviewed source blob `d5b86bb2ce2ed2a8d11b55d95faee15fee2ee67d`. The running coupling fixes $K>0$ in $\beta=4\log N/K$. Uniformity below concerns $0\le m_N\le1/2592$ at that fixed $K$. [Fixed-cap theorem (1)–(3)](../physical_period/positive_cap_coefficient.md)

**The positive limiting mass.** On a sequence with $m_N\to m>0$, fix $\lambda=1/(7m)$ before taking $N$ large. The three terms of $(D_h-D_0)f$ have squared-norm multipliers $17/10,\ 1717/700,\ 1717/7$. Their reciprocals sum to one, proving the required three-term inequality by weighted Cauchy–Schwarz. With $t=99/100$ the augmentation $\lambda/(1-t)$ retains exactly $\lambda D_0^*D_0$ and pays $\lambda/t$ times this squared perturbation. Its scalar perturbation is $O_{m,b}(\beta^{-2})$. The retained $W$ coefficient has lower limit
$$
 (1+m)^{-1}-\frac{2(1717/700)}{7t}m
 \ \ge\ 1-\frac{8285}{4851}m .
$$
The retained $J$ coefficient has lower limit at least $1-4(17/10)/(7t)=13/693$. Spending $J/100$ leaves the strict margin $13/693-1/100=607/69300$. On each marked site this expenditure covers the $b/\beta$ scalar loss with stiffness-unit surplus at least $10-(99/100)(21/8)=5921/800$. Positivity of the slow slope follows from $m_N\to m>0$. [Wilson row and bond-square identities](massive_maxwell_decay.md)

The limiting correction in the constrained Maxwell integral is nonnegative. Its multiplier at this penalty is at least $2\lambda/(1+2\lambda)$ since $D(q)\ge2W(q)$. Hence the loss against $b_{\rm pole}$ is at most $(b_{\rm pole}-12G_4(0))7m/(2+7m)$. Combining this with the loss of $W$, the upper bound $b_{\rm pole}<21/8$ and $12G_4(0)>3/2$ gives the strict lower coefficient
$$
 b_{\rm pole}-m\left[\frac{8285}{4851}\frac{21}{8}
                      +\frac72\left(\frac{21}{8}-\frac32\right)\right]
 =b_{\rm pole}-\frac{31123}{3696}m .
$$
For a strictly lower $b$, the threshold $b_*$ and fraction $w$ can both be chosen fixed with $wb_*>b$, while retaining a positive part of $W$ and the indicated residual $J$. The all-period time-column argument applies with these fixed parameters. The mass gap $m/2$ in the unshifted Dirac singular values justifies the log-Pfaffian comparison on the long rectangle. The three-gap Gram estimate uses the compatible cubic tilings. [Constrained coefficient (8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_dirac_maxwell_edge.md) · [All-period temporal estimates](all_spatial_periods_gap_scope.md)

**Uniformity.** On a near-minimizing sequence extract a subsequence with limiting mass $m$ in the closed cap. At $m>0$ the preceding fixed choices give
$$
 (1+m_N)\beta\log\!\left(1+\frac{b}{(1+m_N)\beta}\right)\longrightarrow b.
$$
Take $b$ upwards to the strictly approached coefficient. At $m=0$ the all-period theorem for every nonnegative sequence tending to zero gives the full coefficient $b_{\rm pole}$. This argument permits $\lambda$ and the threshold cutoff for the positive-limit proof to depend on $m$.

For the Gram assertion take any hypothetical sequence on which the best matrix-to-bound ratio diverges, allowing the spin, spatial momentum and test vector to vary. At a positive limiting mass use a fixed coefficient strictly between $b(m)$ and $b_{\rm pole}-31123m/3696$. At limiting mass zero use $b_{\rm pole}-\epsilon/2$ from (8). In each case the chosen coefficient eventually exceeds $b(m_N)$. Increasing that coefficient simultaneously decreases the exponential and the minority diagonal factor $(m_N+b/\beta)^{-1}$, and its fixed bound holds for every test vector and spatial momentum. This excludes the divergent sequence, giving a uniform $C_\epsilon$ on the stated cubes. [Vanishing-mass spin bound (8)](massive_maxwell_decay_scope.md)

The 64-cell integer cubature replay independently gives a fixed Ward-endpoint excess above $13/5$ of at least $414169513/748728750000$. The sharper printed excess $1092256153/748728750000$ follows by exact rational substitution of the 2,048-cell enclosure in the cited archive. I checked both substitutions and the Young multipliers by rational arithmetic and ran the supplied Wilson tilt replay. [Integer enclosure and recorded 2,048-cell run](../physical_period/one_loop_mass.md)

I accept (1)–(3) with the respective spatial cutoff hypotheses. The coefficient is a lower bound on the even–odd energy difference. It leaves the signed Ward fitting determinant and numerator unresolved.
