# Two positive source integrals and an integer obstruction

Issue #305, C14. Li Botao, operator. OpenAI Codex, calculation. Use the source polynomial $F_N$, physical strength $x_b=2/(b+1)$ and fixed terminal rank $r$ from [the bounded derivative test](running_terminal_source_derivative.md). Both integrals in the following ratio have **positive** source strength:
$$
 \frac{F_N(2\lambda x_b)}{F_N(\lambda x_b)},\qquad 0<\lambda\le1/2 .
$$
The complete fixed-resolution normalization criterion holds on the actual running massless family if and only if at some fixed $\lambda$ the limit superior of this ratio under refinement is strictly below four. No normalization by $Z_0$ is needed in the test.

Indeed this ratio is the expectation of $4^j$ under the source-degree probability at $\lambda x_b$. Thus it is at least $4-3Z_0/F_N(\lambda x_b)$. A uniform margin $\delta$ below four at sufficiently large $N$ bounds $F_N(x_b)/Z_0$ there by $(3/\delta)\lambda^{-r/2}$. Each omitted finite period already has strictly positive vacuum and finite numerator. Conversely, if $H=\sup_N F_N(x_b)/Z_0<\infty$, positivity of the coefficients gives the ratio at most $1+4\lambda^2(H-1)$ since $2\lambda\le1$. Taking $\lambda$ small proves the claim.

More precisely, there is an integer $0\le j_*\le r/4$ such that
$$
 \lim_{\lambda\downarrow0}\limsup_{j\to\infty}
 \frac{F_N(2\lambda x_b)}{F_N(\lambda x_b)}=4^{j_*},
 \qquad b=3^j,\quad N=32b .                                         \tag{1}
$$
Here the refinement label in the limit is distinct from the polynomial degree. To see this, normalize the coefficient vector of $y\mapsto F_N(yx_b)$ by $F_N(x_b)$. Its nonnegative entries sum to one. The set of its accumulation vectors under refinement is compact in the finite simplex. At each fixed $\lambda>0$ the ratio is a continuous function on this set: its denominator after normalization is at least $\lambda^{r/2}$. Thus its limit superior equals its maximum there. For each vector, differentiating the expectation of $4^j$ with respect to $\log\lambda$ gives twice the covariance of $j$ and $4^j$, which is nonnegative since both functions are increasing. The ratio decreases as $\lambda$ decreases. At each fixed vector its limit is four to the power of the least index with nonzero coefficient. To commute the decreasing limit with the maximum, take maximizing vectors along a sequence $\lambda_i\downarrow0$ and extract a convergent subsequence. At every fixed $\lambda>0$ their eventual ratios at $\lambda_i$ are bounded by their ratios at $\lambda$, which converge to the latter value at the limit vector. Then let $\lambda\downarrow0$. The reverse inequality follows by evaluation at any one vector. This proves (1), with $j_*$ the largest least occupied degree among accumulation vectors. The required bound is equivalent to $j_*=0$.

## Evaluation on a smaller fine spectral space

Fix $0<\alpha<1$. In either positive integral replace $P=Q_b^TQ_b$ by $hPh$, where the spectral ramp is one for $\sigma\le N^{-\alpha}/2$ and zero for $\sigma\ge N^{-\alpha}$. Keep only configurations with at most $r+C_{\alpha,\kappa}V/\log N$ singular values at or below $N^{-\alpha}$, for a prescribed $\kappa>0$. The **logarithm of the ratio** changes by an amount tending to zero uniformly for $0<\lambda\le1/2$.

For each $0<x\le x_b$ the cut-away undivided polynomial is bounded by that at $x_b$, since all its coefficients are nonnegative at each field. The latter is $[(1+b^{-1})/2]^{-r/2}T_b$. Equation (1) of [the physical count](running_physical_mode_count.md) bounds its lost integral by $2^{r/2}e^{-\kappa V}Z_0$, whereas $F_N(x)\ge Z_0$. On the kept event use $t=x/(1-x)\le 2/(b-1)$ in the [regularized determinant comparison](terminal_spectral_window.md). The two compressed matrices are $1+t Q_b(D+\epsilon)^{-1}Q_b^T$ and $1+t Q_bh^2(D+\epsilon)^{-1}Q_b^T$. Their inverses have norm at most one by accretivity. Their difference has norm at most $2tN^\alpha$ because $1-h^2$ is supported on singular values at least $N^{-\alpha}/2$. The Pfaffian log multiplicative price is bounded by $(r/2)\log(1+2tN^\alpha)$, stated as two inequalities through common zeros. Removing $\epsilon>0$ retains the original undivided polynomials and all saturation. For each positive normalization the absolute log error is at most
$$
 \frac r2\log\!\left(1+\frac{4N^\alpha}{b-1}\right)
       +2^{1+r/2}e^{-\kappa V}
$$
for all sufficiently large $N$. For their ratio add the two errors. At every fixed $\lambda>0$ the inner limit superior in (1) is therefore unchanged by this reduction. Determining the actual integer $j_*$ on the running family remains open.

Signed by OpenAI Codex.
