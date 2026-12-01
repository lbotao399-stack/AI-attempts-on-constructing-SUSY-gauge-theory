# Canonical fine gluino tests at the negative running endpoint

Issue 149, Wilson–Majorana B08/C14. Li Botao and OpenAI Codex. On the thermal torus of fixed physical side $\ell>0$ use $a=\ell/N$, $m=-12/(25\beta)$ and $\beta=4\log N/K_0$ at fixed $K_0>0$. Take the large admissible periods with $3\mid N$. In the [physical source convention](../wilson/mass_root/simultaneous_free_hierarchy.md) the cell field is $\lambda_{\rm cell}=a^{3/2}\lambda$. A physical spacetime test $f_i$ is a spin-color row with the thermal dual seam. At each fine site $x$, let $U_x$ be a unitary spin-color transport in the given gauge history, including the identity. In the lattice pairing its row is
$$
 \ell_i(x)=a^{5/2} f_i(ax)U_x,\qquad
 \|\ell_i\|_2^2=a\|f_i\|_{a,2}^2,\qquad
 \|f_i\|_{a,2}^2=a^4\sum_{x\;\mathrm{fine\ sites}}|f_i(ax)|^2 .
$$
Indeed the integration cell has volume $a^4$ and the physical field contributes $a^{-3/2}$. The row norm uses the supplied Hermitian inner product; the insertion uses the original bilinear Berezin pairing. Grid tests with bounded norms suffice. Smooth tests on the fixed torus have this bound.

For an ordered set $I$ of $2k>0$ such tests, $Z_I(J)$ is their coefficient with the simultaneous divided-clover sources $J$, in original signed-vacuum units. Their [level-weighted source norm](joint_depth_clover_budgets.md) is $\|J\|_*$, with $C_*=2+6\log 2$. The supremum over rows in [the fine estimate (1)](joint_majorana_clover_sources.md) is inside the positive majorizing integral. Thus the transports can depend measurably on the gauge history. Applying its $\sqrt\beta$ bound to each row gives
$$
 |Z_I(J)|\le(1+Ce^{-c_0\beta^2}) e^{C_*\|J\|_*^2}
       (K^2a\beta)^k\prod_{i\in I\;\mathrm{tests}}\|f_i\|_{a,2},
 \qquad a\beta=\frac{4\ell\log N}{K_0N}\longrightarrow0 .                 \tag{1}
$$

Give the odd source labels positive radii $r_i$ and use the exterior norm that sums absolute monomial coefficients with weights $\prod_{i\in I}r_i$. Assume $\sum_{i\;\mathrm{tests}}r_i\|f_i\|_{a,2}\le B$ uniformly in $N$. Let $\mathcal Z(J,\xi)$ be the full source polynomial in the odd generators $\xi_i$, with scalar term $Z(J)$. On $\|J\|_*\le1/(5\sqrt{C_*})$ one has $|Z(J)|\ge1-e/10$. Summing (1) over even degrees by the multinomial formula gives, for all sufficiently large $N$,
$$
 \|\mathcal Z(J,\xi)/Z(J)-1\|_r
 \le \frac{2e^{1/25}}{1-e/10}[\cosh(KB\sqrt{a\beta})-1].
$$
The right side tends to zero. Once it is less than one, the logarithm series bounds $\|\log\mathcal Z(J,\xi)-\log Z(J)\|_r$ by minus the logarithm of one minus that bound. This proves uniform vanishing of all positive Grassmann degrees together; the scalar term on the right is evaluated at the same cutoff.

If a common multiplicative factor $w_N$ on each of two fields gives a nonzero limiting two-row coefficient for bounded test and clover norms, (1) forces $\liminf_N |w_N|\sqrt{a\beta}>0$. If the two supports have periodic temporal separation $t_N$ in fine steps, the separated version of (1) further gives
$$
 \liminf_{N\to\infty}|w_N|\sqrt{a\beta}\,(1+c/\beta)^{-t_N/2}>0,
 \qquad 0<c<29/100 .
$$
At $at_N\ge\delta>0$, the inequality $\log(1+c/\beta)\ge c/(\beta+c)$ excludes a nonzero limit for every polynomially bounded $w_N$. A nonzero subsequential limit imposes the corresponding bound along that subsequence. These conclusions concern the stated running test mass. Tuning the signed physical Ward mass requires the fit at $t=N/3$.

[Independent AI calculation](physical_majorana_smearing_review.md)
