# Fixed Borel events and one-sided conditional estimates

Use the notation of [the physical comparison](physical.md). Write $\mu=\pi_s$, $X=X_1$, $k=1+t^2$, with $s=s(t)$ and $s(r)^2=(m^2+r^2)/(1+r^2)$. Then $D=\mathbb E_\mu e^{k(\mathbb E_\mu X-X)}$.

### Read a branch from ordinary probabilities

Let $S\subseteq R$ be Borel sets of positive $\mu$-mass. Put $\mu_x=\pi_{s(t e^{x/2})}$, keeping $R,S$ **fixed** along this path. Define

$$
\ell(S\mid R)=k\left.\frac d{dx}\log\frac{\mu_x(S)}{\mu_x(R)}\right|_{0}
=k(\bar X_S-\bar X_R)=\bar Y_S-\bar Y_R
$$

where bars are conditional means. The formula uses the integrand $g\rho_1(A_m,t e^{x/2})$ for both sets. Its derivative equals the integrand times the current $X_1$. On a unit neighborhood of any $x_0$ the derivative is bounded by $N/4$ times the integrand at $x_0+1$. This continuous majorant is integrable for the finite link restriction. Differentiation under the integral and the log rule on positive masses give the equality. The elementary normalization factor cancels in the ratio.

See [event integration](WardResolventEvent.lean), [ordinary log response](WardResolventResponse.lean) and [the physical loss function](WardResolventHistory.lean). No assumption of independence, product structure of the events, or smoothness of their boundaries is used. When an event is selected by a spectral threshold, calibrate it once and freeze it throughout the derivative. A moving event can introduce a different term.

### Combining estimates

A budget $w$ on $S$ means the division-free inequality

$$
\int_S e^{-kX}d\mu\le\mu(S)e^{w-k\bar X_S}.
$$

It is automatic on a null cell. At the root it states $D\le e^w$. Partition $R$ into finitely many disjoint Borel children $S_i$. Write $p_i=\mu(S_i)/\mu(R)$ for a non-null parent and $\ell_i=\ell(S_i\mid R)$ on the non-null children. Null terms vanish throughout. One has $\sum p_i\ell_i=0$ exactly. Given child budgets $w_i$, any $w_R$ satisfying

$$
\sum_i p_i\exp(w_i-\ell_i)\le \exp(w_R)
$$

is a valid parent budget. This is [`price_glue`](WardResolventTree.lean) after extracting the parent mean. The following sufficient estimates use a common child budget $w$.

| Verified condition | Sufficient parent budget |
|---|---|
| $\sum p_i(e^{-\ell_i}-1+\ell_i)\le u$ | $w+u$ |
| $\ell_i\ge-\alpha$, $\alpha\ge0$, and $\sum p_i\ell_i^2\le u$ | $w+e^\alpha u/2$ |
| $\ell_i=z_i+r_i$, $z_i\ge0$, $\lvert r_i\rvert\le\alpha$, $\sum p_i z_i\le u$ | $w+e^\alpha\alpha^2/2+u$ |

Indeed, let $Q(x)=e^x-1-x$. Centering kills the linear term, and $1+u\le e^u$. For $x\le\alpha$, $\alpha\ge0$, $Q(x)\le e^\alpha x^2/2$. For $z\ge0$, $Q(x-z)\le Q(x)+z$. Thus a large **positive** response can be paid linearly. A large negative response has no such estimate. See [centering](WardResolventPartition.lean), [exponential remainder](WardResolventBennett.lean), [aggregation](WardResolventSplit.lean), [likelihood and Fisher bounds](WardResolventFisher.lean), [positive excess](WardResolventExcess.lean) and [terminal oscillation](WardResolventLeaf.lean).

A possible scale calculation explains the distinction. Suppose a finite revealing scheme has at most $C V a_j^{-4}$ steps at each scale, conditional regular widths $\alpha_j\le C(a_j/\beta_j)^2$ uniformly bounded, conditional positive excess means $\le C(a_j/\beta_j)^4$, and a bounded terminal budget. The total added budget would be at most $C' V\sum_j\beta_j^{-4}$, bounded for linear growth of $\beta_j$. This is a sufficient schedule, **not a verified decomposition of the interacting history**. Conditional bounds must hold on the actual branches used, or one must pay the nonuniform child budgets in the exact sum.

### A canonical finite test without a chosen history

For $0\le i\le N$ set $S_i=\{i\le X<i+1\}$. These Borel sets cover all configurations since $0\le X\le N/4$. For non-null cells evaluate the branch response relative to the whole space, and let

$$
T=\sum_i\mu(S_i)\exp(-\ell(S_i\mid\Omega)).
$$

At most $N+1$ event masses and first log derivatives are needed. By Jensen on each cell, its contribution to $D$ is at least its term in $T$. By oscillation at most one in $X$ it is at most $e^k$ times that term. Therefore

$$
T\le D\le e^k T.
$$

See [bins](WardResolventBins.lean), [conditional Jensen](WardResolventJensen.lean), [cell inequalities](WardResolventCell.lean) and [the finite test](WardResolventFinite.lean). The lower inequality holds for any finite fixed partition. A coarse lower bound alone cannot give the upper inequality without control inside the cells.

For $|F(0)|\le b$, $|F'(0)|\le d$, the resulting upper bound for $P_2(\sqrt{v/(2e)})/Z_m$ is $e^{Nv^2/(8e^2)+b+d+k}T$. Conversely $T\le e^{b+d}P_2(\sqrt v)/Z_m$. In particular knowing only low-degree moments of the centered derivative would leave the lower tail in this test unaccounted for.

If a root budget $w$ is supplied directly, [`physical_word`](WardResolventWords.lean) bounds the original normalized undivided linear word by $e^{Nv^2/(8e^2)+b+d+w} C$. Here $C$ bounds the [ordinary border row cost](../mass_gap_u04_actual_ward_gram_20261230/README.md) at the lower threshold on the gauge support, and the row family is continuous. Neither the number of bins nor their existence supplies this uniform estimate for arbitrary local composite fields.
