# C14: factorial failed-cell supplier on the original high-weight contour

This refines the [failed-cell heat count](c14_failed_cell_heat_count.md) and [joint weighted tail](c14_joint_weighted_tail_supplier.md). The [fixed-period total-action exclusion](c14_flat_rounding_exclusion.md) deletes negative configurations only below $S_W\le (\delta/96)^4/L_W$. Its exponential gain is $\exp[-(\delta/96)^4/(L_Wg^2)]$, not a gain exponential in the number of cells. In particular it gives no suppression at $\delta\asymp g^2$. The following supplier keeps the original weights and asks for local correlated moments instead.

Let a fixed partition have $J$ cells of size at most $S$, with the exact contractible holonomy anchor criterion from the companion. Write $F_j$ for its failure indicators, $M=\sum_j F_j$, and $B$ for the failed sites, so $|B|\le S M$. Fix a positive good-cell internal gap $\gamma$ and comparison lazy eigenfunction density factor $C_k(\zeta)=(1-\zeta/8)^{-2k}p_{2k}(x,x)$, as proved in the heat-count note. For $0\le\zeta=u-\delta<\min(\gamma,8)$, the original low-four statistic satisfies
$$
 s\le u\quad\Longrightarrow\quad
 M\ge b(u):=\max\left\{1,\left\lceil\frac{1-\zeta/\gamma}{S C_k(\zeta)}\right\rceil\right\}.
$$
Use $k$ chosen independently of the field. If $b(u)>J$ the event is empty. For $1\le r\le b(u)$, $\mathbf1_{M\ge b(u)}\le\binom M r/\binom{b(u)}r$ pointwise. Therefore
$$
 W_N(u)\le\frac{\displaystyle\sum_{I\subset\{1,\dots,J\},\,|I|=r}
               \mathcal M_N(I)}
                  {\binom{b(u)}r},\qquad
 \mathcal M_N(I)=
 \frac{\int e^{-S_W/g^2}P_+R_>\,\mathbf1_{E_-}\prod_{i\in I}F_i\,dU}{Z_-}.
$$
Every term includes the original same-action Wilson weight, positive reflected Pfaffian, retained high product, original negative sign, and signed thermal denominator. This exact factorial test avoids a raw union penalty when a low mode requires many failures. It is stronger to prove a uniform pointwise ordered reveal bound under the high-weight, negative-event-restricted positive measure, but no such bound has been proved. No independence of the cells is necessary for the displayed inequality.

A concrete sufficient target is an upper bound on the *sum* of these exact distinct-cell moments at dyadic $u$, with $\sum_{|I|=r}\mathcal M_N(I)\le \binom{b(u)}r A_N u^p$ and $A_N\delta_N^{3p/4}=O(1)$ for a fixed $p>2$. A simpler but stronger form is $\mathcal M_N(I)\le H_N p_N^r$ for every fixed list: then
$$
 W_N(u)\le H_N\frac{\binom J r}{\binom{b(u)}r}p_N^r
          \le H_N\left(\frac{Jp_N}{b(u)-r+1}\right)^r .
$$
If there is no uniform positive good-cell gap above $u-\delta$, this supplier is unavailable on that range and cannot cover the integral in the sign criterion. Even with bounded cells and gap, away from the diffusive scale $b(u)$ is only of order $(u-\delta)^{-2}/S$ in the useful Gaussian regime, rather than order $J$. A small single-cell failure probability independent of $N$ will not suffice in that case. Shrinking or scaling the cell criterion must be audited with the actual good-cell gap and joint failure statistics. No approximate critical mass scale is assumed here.

## Why a local action estimate is not already this supplier

If an event implies a local plaquette action $S_{\Omega}\ge a$, an elementary exponential estimate can use $\exp[-a/(2g^2)]$ **only with** the remaining integral at locally modified action $S_W-S_\Omega/2$. For disjoint support and total penalties, the same calculation applies to the corresponding union. The resulting integral still includes $P_+R_>\mathbf1_{E_-}$ and needs an original physical normalization comparison; it is not normalized by the original $Z_-$ for free. Moreover failure of the present loop-anchor test is not an action-lower event: perfectly flat fields have every contractible anchor fail. The anchor mechanism therefore cannot turn an ordinary high-plaquette Peierls probability into the required factorial moments. The exact missing control is on *low anchor energy conditioned jointly on odd Pfaffian parity and weighted by the retained high product*, or an alternative local observable whose failure has both an action implication and the same deterministic low-mode counting guarantee.


More precisely, for an actual route using a local action barrier, define $I(\theta)=\int e^{-(S_W-\theta S_\Omega)/g^2}P_+R_>\mathbf1_{E_-}\,dU$ with the same mass and unchanged spectral factors. When $I(0)>0$ its exact nonnegative derivative is $(\log I)'(\theta)=g^{-2}\mathbb E_\theta S_\Omega$. To pay the half-action Chernoff comparison it is sufficient to verify
$$
 \log\frac{I(0)}{Z_-}+\frac1{g^2}\int_0^{1/2}\mathbb E_\theta S_\Omega\,d\theta
 \le \frac{a}{2g^2}+\log(\text{desired normalized bound}).
$$
The analogous identity holds with any additional common fixed indicators retained. An unconditioned pure-gauge bound on a local plaquette is not this moment; the expectation is under the original spectral weight and sign event, with the local interpolation explicitly paid. The derivative identity does not make the anchor-failure event imply such a barrier.
