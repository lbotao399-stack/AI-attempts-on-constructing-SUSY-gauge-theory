# Effect of sharing the temporal origin between two Ward histories

At the prescribed coupling $\beta=4\log N$ and $t=N/3$, the cluster records give a sign reversal from coupling two histories while preserving both of their measured one-history laws. The table holds on every mass $|2592m|\le1$. The first two signs are those of the independent numerator $P$ and determinant $\widehat\delta$. A crossing interval bounds the fraction of **additional forced synchronization** that makes that quantity vanish.

| Period and temporal origins | Independent $P,\widehat\delta$ | Numerator crossing | Determinant crossing |
|---|---|---|---|
| 36, all 36 | $-,-$ | $(39/10000,42/10000)$ | stays negative |
| 42, all 42 | $-,+$ | $(7/100,39/500)$ | stays positive |
| 48, 14 specified below | $+,+$ | $(49/100,55/100)$ | $(19/500,1/25)$ |

In each row use one archived adjoint field, uniform spatial translations, and the conditional Wilson distribution on all its fundamental center lifts. The oriented Pfaffian and the center partition are invariant under translation, with the antiperiodic spin seam translated with the fermion. For each independent draw use a uniform temporal origin in the indicated set. With probability $\theta$ instead draw one uniform time origin for both histories; conditional on that origin still choose spatial translates and center lifts independently. The one-history marginals are unchanged for $0\le\theta\le1$. Even at $\theta=0$, independent draws can select the same time origin by chance.

If $s_i(j),\tau_i(j),c_i(j)$ are the six normalized one-history rows at temporal origin $j$, let angle brackets denote the uniform average over those origins. The numerator in this coupling is exactly
$$
 (1-\theta)\big[\langle s_2\rangle\langle\tau_1\rangle-
                       \langle s_1\rangle\langle\tau_2\rangle\big]
 +\theta\langle s_2\tau_1-s_1\tau_2\rangle .
$$
For the determinant replace $(s_2,s_1)$ by $(c_1,c_2)$ and interchange $\tau_1,\tau_2$. These expressions are normalized by the same one-history partition squared. When the endpoint signs are opposite, the unique crossing in $\theta$ is $a/(a+b)$, where $a$ and $b$ are the positive absolute endpoint values. Interval evaluation is increasing in $a$ and decreasing in $b$.

The [replay](replay_origin_pairing.py) uses all 64 closed cells in $2592m$, degree-six interval mass curves, their full inverse-remainder bounds, and the independent surface and field digests. The 32-round price in each field exceeds $5/8$, the real-part gap after the mass shift exceeds $1/1024$, and the complete center-lift correction to each time-conditional row is below $2^{-40}$. It is included before forming either product. The period-48 sample is frozen at origins $0,1,6,7,9,10,11,12,13,14,16,18,19,20$ of the sixteen-sweep cold field, seed 19290480. These were fully returned records at the freeze; no inference here uses its other 34 time origins. [Period-48 archive](cold48_fourteen_origins.xz) · [Source records and price proof](physical_orbit_measure.md)

In particular, forcing the same time origin with probability $1/200$ reverses the numerator throughout the complete period-36 orbit. On the indicated period-48 marginal, forcing it with probability $1/24$ reverses the denominator while the numerator stays positive. Each effect can change the reported Ward mass sign with the same one-history gauge, fermion and source data. The B08 physical sign requires independent histories and integration over the remaining adjoint fields.
