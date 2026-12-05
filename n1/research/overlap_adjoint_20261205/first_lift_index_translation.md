# Translation by one unit of charge under the first physical block

Issue #305, adjoint overlap C14/C15. Li Botao, operator. OpenAI Codex, derivation. Input main `4c5eca75db969d1e115854f00fcf1255184fb0fc`. With the same first-step scalar Majorana law, preserved data $\mathcal D$, thermal period $N$, volume $V=N^4$, and integer fine charge $\nu/4$ as in [the first-lift fluctuation proof](first_lift_index_fluctuations.md), fix $\epsilon>0$ and the corresponding microscopic insertion. For $0\le m\le1$ and $\beta/\log N$ in a fixed compact subinterval of $(0,\infty)$,
$$
 \mathbb E\operatorname{Var}(\nu/4\mid\mathcal D)
 \ \ge\ c_\epsilon V e^{-(2\pi^2+\epsilon)\beta}.
$$
Write $d_{\rm TV}$ for the supremum over events of the absolute difference of their probabilities. With $\mathcal L(\cdot\mid\mathcal D)$ the conditional distribution under this same physical block,
$$
 \mathbb E\,d_{\rm TV}\!\left(\mathcal L(\nu/4+1\mid\mathcal D),
                              \mathcal L(\nu/4\mid\mathcal D)\right)
 \ \le\ \frac{C_\epsilon}{\sqrt{V e^{-(2\pi^2+\epsilon)\beta}}}
                    +e^{-c_\epsilon V}.                               \tag{1}
$$

### Variance on a full flip orbit

Condition on the [full orbit of the disjoint active cubes](conditional_index_fluctuations.md) and let $M$ be their number. Each of the $2^M$ configurations has positive relative weight on almost every such orbit. Label the successes by $X_i=1$, failures by $X_i=0$, and put $S=\nu/4$. Its increment on changing one failure to success is exactly one. For cube $i$ write $\mathbb E_i$ for expectation with the other flips fixed, $p_i=\mathbb E_i X_i$, and $v_i=p_i(1-p_i)$. Set $\lambda=e^{-(2\pi^2+\epsilon)\beta}$. The previously proved one-flip cost gives
$$
 c_\epsilon\lambda\le\frac{p_i}{1-p_i}\le C_\epsilon .
$$
For $i\ne j$, changing $X_i$ changes the log odds at $j$ by the mixed finite difference of the log density. The gauge part cancels since the changed plaquettes are disjoint. The [exponential estimate for the physical Pfaffian](first_lift_local_action.md) bounds the absolute mixed difference by $C_\epsilon e^{-\eta s_{ij}/4}$, where $s_{ij}$ is the fine-grid distance between the two fixed supports. These bounds have uniformly finite row sums by the fixed center grid and four-dimensional sphere count. In what follows $\Delta_i$ is the value at success minus the value at failure with all other flips fixed.

On this orbit let $H_i=X_i-p_i$. Then $\mathbb E_i H_i=0$ and $\mathbb E_i(H_i f)=v_i\Delta_i f$ for every function $f$ of the flips. Hence
$$
 \operatorname{Cov}\!\left(S,\sum_{i\ {\rm active}}H_i\right)
   =\sum_{i\ {\rm active}}\mathbb E v_i,\qquad
 \mathbb E H_iH_j=-\mathbb E(v_i\Delta_i p_j)\quad(i\ne j).
$$
The logistic function has derivative at most $1/4$, so the mixed log bound makes $\sum_{j\ne i}|\Delta_i p_j|$ uniformly bounded. The variance of the sum of the $H_i$ is at most $C_\epsilon\sum_i\mathbb E v_i$. By Cauchy–Schwarz, $\operatorname{Var}S\ge c_\epsilon\sum_i\mathbb E v_i\ge c_\epsilon M\lambda$ on every orbit. The [first-lift action shell and frame count](first_lift_index_fluctuations.md) give $M\ge c_\epsilon V$ except with probability at most $e^{-c_\epsilon V}$. Conditioning down to $\mathcal D$ and using total variance proves the assertion.

### Translation in total variation

On an orbit with $M>0$ consider the two centered random variables
$$
 Y_i=X_i/p_i-1,\qquad W_i=1-(1-X_i)/(1-p_i).
$$
For any bounded function $f$ on the integers,
$$
 \mathbb E[f(S+1)-f(S)]
 =\mathbb E\big[Y_i f(S)+W_i f(S+1)\big].                            \tag{2}
$$
Indeed with $T=S-X_i$ fixed when conditioning at $i$, the right side conditional on the other flips equals $(1-p_i)[f(T+1)-f(T)]+p_i[f(T+2)-f(T+1)]$. Also $\mathbb E_iY_i^2=(1-p_i)/p_i$ and $\mathbb E_iW_i^2=p_i/(1-p_i)$.

Write $\ell_j=\log(p_j/(1-p_j))$. For $i\ne j$ the two possible values of $Y_j$ at $X_j=1,0$ are $e^{-\ell_j},-1$, respectively. Those of $W_j$ are $1,-e^{\ell_j}$. The endpoint odds bounds and the mean-value theorem applied between the two real logits therefore give
$$
 |\Delta_i Y_j|\le C_\epsilon\lambda^{-1}e^{-\eta s_{ij}/4},
 \qquad
 |\Delta_i W_j|\le C_\epsilon e^{-\eta s_{ij}/4}.
$$
For every $g$, $\mathbb E_i(Y_i g)=(1-p_i)\Delta_i g$ and $\mathbb E_i(W_i g)=p_i\Delta_i g$. Sum the off-diagonal bounds and the second moments to obtain
$$
 \mathbb E\!\left(\sum_{i\ {\rm active}}Y_i\right)^2
       \le C_\epsilon M/\lambda,\qquad
 \mathbb E\!\left(\sum_{i\ {\rm active}}W_i\right)^2
       \le C_\epsilon M .
$$
Average (2) over $i$ and apply Cauchy–Schwarz to each sum. Taking $f$ to be the indicator of any set of integers gives the orbit translation bound $C_\epsilon/\sqrt{M\lambda}$. Total variation is convex under mixing. The orbit determines $\mathcal D$, and on exceptional orbits the distance is at most one. This proves (1).

For each integer $h$, the difference of the translated and untranslated probabilities of the half-line through $h$ is exactly the atom at $h$ in absolute value. Consequently (1) also bounds $\mathbb E\sup_h\mathbb P(\nu/4=h\mid\mathcal D)$. On the subfamily $\limsup\beta/\log N<2/\pi^2$ choose $\epsilon$ so that $V\lambda$ diverges. Under the massless first-step law, the probability of the *entire support of the fixed-rank terminal top density* then tends to zero: its nonzero weight requires $|\nu|/4\le r/8$ for $r=12\cdot32^4$, so multiply (1) by $2(r/8)+1$. This is an upper bound on the first-step probability of that support. The final density can reweight the surviving configurations, and its expectation in original massless vacuum units is still open. At the one-loop slope $3/\pi^2$ the translation bound does not give vanishing.
