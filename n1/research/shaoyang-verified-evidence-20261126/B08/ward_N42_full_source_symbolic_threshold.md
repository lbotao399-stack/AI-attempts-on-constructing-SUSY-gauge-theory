# B08: six-channel finite-N42 source threshold

Conditional on the staged actual-chart, Haar and global exterior lemmas, the original six normalized, rescaled full-probe Wilson channels are within $1/20$ of their matched PR81 leading values over an explicit, extremely small interval. This is not uniform in $N$, a useful numerical coupling, a fixed-output equation, a physical trajectory or a milestone upgrade.

Inputs: [PR81 channels](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#L3-L51), [exact leading source matching](ward_gaussian_leading_match.md), [actual signed denominator](ward_vacuum_measure_matching.md), [actual-chart exterior bound](ward_global_tree_haar_upper.md), [exterior source envelope](ward_six_channel_curvature_power.md), [actual central core and outer bound](ward_central_core_outer_source_budget.md), [full-probe interval cap](ward_finite_tree_interval_N42.log).

## Common units

Let $D=d+6=9V-3$, $V=42^4$, $R_c=10^{-11}$, $r_*=R_c/4$, $L=\log(1/g)$ and $P_0=P_m(\xi)>0$ be the original full Pfaffian at a central background. Write $\mathcal N_i=N^{q_i}g^{-2}\int J_i e^{-S_W/g^2}$, with $J_i$ the original unnormalized source integrand, $q_i=4$ for $c_i$ and $5$ for $\tau_i,s_i$. The physical rescaled channel is $\mathcal N_i/Z$. The matched leading source is $a_i B_0$, $B_0=K_N P_0g^D L$, where the **same** $K_N=8J_0G$ as the vacuum uses central Haar $J_0$, angular-normal mass $G$ per sector, sixteen centers, and radial width $L/2$. We verify
$$
 |\mathcal N_i/B_0-a_i|\le C_s/L,\qquad
 C_s=2\cdot 10^{70}N^8 189^{6V}
       +24\cdot2^D C_{\mathrm{co}} N^8 189^{6V}/K_N.              \tag{1}
$$
$C_{\mathrm{co}},K_N$ are the explicit positive constants of the vacuum match (its rational lower substitute for $K_N$ is allowed).

## Central ledger

On the named $\sqrt g\le r\le r_*$, $\|Y\|_\infty\le r_*$ region keep the exact longest-row cuts, $q=g/r^2$, $Z=(g/r)v$, $Y=gy$. This region is inside the actual chart by $|A+Y|_\infty\le2r_*<R_c$. First replace the actual cofactor and clovers by frozen cofactor and linear curl plus **full** constant commutator $J_i^{0,q}$ under actual action and density. Then replace Haar, then action, then remove the parallel order-$q$ source component to get the exactly matched $J_i^{0,0}$. Finally extend the omitted leading-model cuts and adjust radial width. Bound omitted **actual** portions separately.

Put $A=189^{6V}$, $B=1+\|v\|+\|y\|$. Both frozen source envelopes after scaling by $N^{q_i}/(P_0g^2)$ are at most $2304N^8 AB^2$ on their respective domains: per-plane source $\le4B$, spin trace $\le4$, plane pair count $\le6^2$, cofactor bound divided by $P_0$ at most $9^{6V}/21^{-6V}=A$. The full $q=0$ model has the same envelope globally, since the curl has norm at most four, its clover extraction does not increase that, and the linear constant term has norm $\sqrt P\le2\|v\|$. Both shifted sinks are entire current rows with absolute coefficients summing to one.

The full-chart $\lambda_f=1-8820R_c$ Gaussian has mass ratio $<4$ to $E_0$. Its normalized $\mathbb E B^8<10^{45}$ at fixed angle/longitudinal coordinate: covariance caps give $\mathbb E\|v\|^8<1$, $\mathbb E\|y\|^8<(4\cdot10^9)^4$, and convexity gives $3^7(2+(4\cdot10^9)^4)<10^{45}$. This also covers the stronger named-annulus comparison and the independent isotropic $v$ boundary replacement. Extend nonnegative majorants to full normal variables only after proving the source bounds on their relevant domains.

Each right coefficient below multiplies $N^8 A\,10^{45}$ in **one** sector's unlogged units $J_0P_0 Gg^D$.

| Contribution | Payment | Coefficient |
|---|---|---:|
| Actual source replacement | [Six-channel remainder](ward_central_six_channel_insertion_remainder.md) gives $\le10^{15}N^8 A(r+g\|y\|)B^2$ using $k=6V-1<19\cdot10^6$, $e<3$. Density ratio $<2$, Gaussian ratio $<4$, radial integrals of $r,g$ each $<1$. | $10^{17}$ |
| Source-weighted Haar | $|J/J_0-1|\le2 C_H(r+g\|y\|)^2$, $2C_H<10^{17}$. Multiply by 2304, Gaussian ratio $<4$, radial integrals of $r^2,2gr,g^2$ each $<1$. | $10^{23}$ |
| Source-weighted action | [Actual action difference](ward_central_action_remainder.md): $(V/3)r^2\|v\|^2+(V/6)q^2\|v\|^4+24r\|y\|^2+8g\|y\|^3$. Radial factors each integrate to $<1$; normal degree after source at most six. Multiply by 2304 and Gaussian ratio $<4$. This is coarser than the [weighted price](ward_central_source_weighted_action_swap.md). | $10^{12}$ |
| Remove parallel $q$ source | Per-plane difference $\le q\|v\|^2$, product difference $\le8qB^3$ with the two original $4B$ envelopes. Price $\le2304N^8AqB^3$, and $\int q\,dr/r\le1/2$. | $10^5$ |
| Model longest-row cut | At fixed $v$, excluded $u$ volume $\le8q^2\|v\|^2$. Compare isotropic inverse covariance $V$ to integrated leading angular mass, factor $8/(\pi^2/4)<4$ per face, and $\int q^2\,dr/r\le1/4$. | $10^5$ |
| Model $Y$ omission | Markov factor $(g/r_*)^2\|y\|^2$ with radial prefactor $\le r_*^2/8<1$, degree at most four. | $10^5$ |
| Radial width | $\log(1/r_*)<28$ times the same signed Gaussian model in its absolute envelope. | $10^5$ |
| Actual omitted central pieces | Actual-source core, outer and strip prices sum to $<207$; actual Haar cap $2J_0$, normalized source prefactor $\le528N^8P_0$. | $10^6$ |

For the slab estimate, the excluded half-width for one coordinate is at most $q^2|v_j|^2$, so union with the other two intervals of length two gives the factor eight. The cube denominator $\pi^2/4$ is exactly the angular-normal value of the vacuum match at fixed face, so no extra angular normalization is introduced. Model omitted cuts can overlap and are bounded by their sum. All radial estimates hold for $0<g\le r_*^2$ (the $g$ and $g^2$ factors use maximization of their product with $\log(r_*/\sqrt g)$). The central costs sum to less than $10^{70}N^8 A$ in that common unlogged unit. Sixteen centers divided by $B_0$ give $2/L$ times this cost.

## Exterior and normalized threshold

On the whole complement of **the same actual charts**, $|J_i|\le2\sqrt{p_sp_o}N^3 S_W\,9^{6V-1}$. The pointwise bound $S_We^{-S_W/g^2}\le(2/e)g^2 e^{-S_W/(2g^2)}$ pays the complete original $g^{-2}$, including both shifted sinks. The explicit tree bound at half inverse coupling gives $C_{\mathrm{co}}2^{D/2} g^D$. Bounding by $2^D$, using $p_s,p_o\le6$ and $P_0\ge21^{-6V}$, gives the exterior term of (1). No exterior sign is assumed.

The signed vacuum gives $|Z/B_0-1|\le C_{\mathrm{vac}}/L$, $C_{\mathrm{vac}}=310+189^{6V}C_{\mathrm{co}}/K_N$. Set
$$
 g_0=\min\{r_*^2,\exp[-\max(40 C_s,8122 C_{\mathrm{vac}})]\}.
$$
Then $0<g\le g_0$ and $|m|\le1/2592$ give $|\mathcal N_i/B_0-a_i|\le1/40$ and $|Z/B_0-1|\le1/8122$. The staged full-probe outward bound $|a_i|\le203$ implies exactly
$$
 |\mathcal N_i/Z-a_i|\le (1/40+203/8122)/(1-1/8122)=1/20.
$$
For another original probe use its independently verified leading cap. Together with the outward full-probe N42 determinant bracket, this estimate gives an original fixed-bare full-probe zero at each $0<g\le g_0$: throughout the mass window the determinant stays positive, the original numerator has opposite endpoint signs, and normalized expectations are continuous because the compact polynomial integrals have $Z>0$. The intermediate value theorem gives existence only. Uniqueness, physical scaling, and the fixed-output trajectory remain outside this estimate. If a staged actual-chart, exterior or signed-denominator proof is not yet accepted, the corresponding step remains conditional on that named lemma. The companion exact fixture checks this coarse ledger and units, not a simulated compact integral.
