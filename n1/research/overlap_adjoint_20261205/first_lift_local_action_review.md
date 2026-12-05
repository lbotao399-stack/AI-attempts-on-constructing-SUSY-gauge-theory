# Independent review of exponential locality at the first physical lift

Reviewed `first_lift_local_action.md`, Git blob `df0b6e1aa5025dd0c342fb6d0e286055647459f2`, SHA-256 `fc0335f34b35ba186b801abb42f22fb83e4f44d08f68a376e0eec75ae00e1484`. Physical domain and signs agree with `uv20_exact_blocking.md`, the full-collar lift review, the left/right oriented chart of `marked_locality.md`, and the November Wilson sign at `986dd35e0c0c930b90b0cd5886fb066ff7126be0`. I checked the first fundamental thermal lattices and all widths allowed by that lift: the disjoint width-three cells use the original increasing paths and the retained temporal period is even.

The normalized overlap is $D=(1+\mathrm{chir}\,\mathrm{sgn}H)/2$. On the real collar, $H/7$ times the binomial series in $1-H^2/49$ gives exactly $H(H^2)^{-1/2}$ by the self-adjoint spectral calculus, including both signs of $H$. The identity $\operatorname{Re}D_m-D_m^*D_m=m(1-m)(1-D^*D)\ge0$ holds at both mass endpoints; $P=Q_3^*Q_3$ is an orthogonal projector. Expanding $(D_m-P)^*(D_m-P)\ge0$ yields $L_m^*L_m\le 2\operatorname{Re}L_m$. Consequently $(1-L_m/2)^*(1-L_m/2)\le1-\operatorname{Re}L_m/2\le1-1/312$. No normality of $L_m$ enters.

The proof's cutoff-independent choices can also be made explicit. In the original three-coordinate exponential chart, the following constants suffice for its equation at lines 17–20:

$$
h=2^{-32},\qquad K=4096,\qquad q'=195/196,\qquad \eta=2^{-25},\qquad \rho=1023/1024.
$$

Each oriented link changes in norm by at most $e^{3h}-1$, and each directional shift is a site permutation. Thus $\|\Delta H\|\le8(e^{3h}-1)<25h$, $\|H(z)\|\le8$ and $\|1-H(z)^2/49\|\le97/98+(14+25h)25h/49<q'$. Products of at most eight oriented links, including reversed paths, change by at most $e^{24h}-1<25h$ by telescoping. The disjoint cells and the coefficient $1/9$ on 81 entries give $\|\Delta Q_3\|,\|\Delta Q_3^*\|<25h$ by Cauchy–Schwarz within each block, where the star on the complex chart denotes the holomorphic reversal of the real adjoint. Hence $\|\Delta P\|<51h$. By telescoping powers on the shared tube, the finite head obeys

$$
\|\Delta B_0\|\le h\left[\frac{25}{28}\left(196+8\cdot196^2\frac{15}{49}\right)+\frac{51}{2}\right]<2^{-15}.
$$

Here $1/28$ is the product of $1/2$ from the contraction, $1/2$ from $D$, and $1/7$ from the sign; the extra factor $1-m$ is at most one. Each tail piece has norm at most $(2/7)(q')^n$. At real fields the sum of tails is at most $(2/7)196\cdot2^{-20}$ since $(1-1/196)^{196}<1/2$. For the exponential length weight $q'e^{2\eta}<199/200$, $d_0=8193$, and $(199/200)^{4097}<2^{-20}$. Therefore the entire weighted sum is at most

$$
\frac{1-1/624+(2/7)196\cdot2^{-20}+2^{-15}}{1-8193\eta}
+\frac{(2/7)200\cdot2^{-20}}{1-\eta}<\frac{1023}{1024}.
$$

All scalar upper bounds on exponentials in these inequalities follow from $e^r\le(1-r)^{-1}$ for $0\le r<1$; for $(1-1/b)^b<1/2$ use $(1-1/b)^b\le e^{-1}<1/2$.

For each word, the assigned length counts all internal microscopic links of $Q_3^*Q_3$ and both Wilson hopping directions, including winding paths with their physical signs. Keeping the finite head as one operator bounds the absolute sum of word norms while preserving cancellations within the head. Removing all words of assigned length greater than $R$ gives log and inverse errors at most $e^{-\eta R}[-\log(1-\rho)]$ and $e^{-\eta R}/[2(1-\rho)]$. There are finitely many retained words. The norm disc of $1-L_m/2$ gives the principal logarithm throughout the tube. On the physical real slice positivity of the oriented Pfaffian along the mass path and $|\det C|=1$ imply $\log\operatorname{Pf}(CL_m)=\tfrac12\operatorname{Re}\operatorname{Tr}\log L_m$. This establishes the site density, also when the original massless $D$ has exact zero modes. Gauge conjugation acts by similarity on each diagonal block.

Each individual path with fewer steps than the shortest walk through the marked links omits at least one of them, so its mixed derivative vanishes. Repeated derivatives at a single link can act on one transport. The complex trace tail has a uniform supremum bound; applying multivariable Cauchy before taking real parts proves the factor $k!(2/h)^k$. In four dimensions the periodic ball of radius $t+1$ has at most $(2t+3)^4$ sites, also on a thin torus. For fixed first link all remaining $k-1$ links and the trace site are within this ball on a contributing walk; their order and orientation cost only a fixed factor at fixed $k$. This proves summed incidence. The two external paths of $Q_3L_m^{-1}Q_3^*$ add at most sixteen; both holomorphic factors have bounded operator norm by the preceding cell estimate. This proves the marked Schur-kernel bound with the stated coarse coefficient $3C'$.

The two local multiplication involutions use disjoint fixed buffers and commute. Each path at a base site reaching only one chosen support cancels from the four-corner difference. All four tail estimates apply separately even for different fine indices. If $s$ is the minimum distance of the support endpoint sets, then $d_x\ge s/2$ and $d_x\ge\operatorname{dist}(x,S_1)$, giving $e^{-\eta d_x}\le e^{-\eta s/4}e^{-\eta\operatorname{dist}(x,S_1)/2}$. The periodic site sum of the last factor costs at most the finite cardinality of $S_1$ times the infinite lattice radial sum. Thus the two-flip estimate is uniform in volume.

I accept the local density, derivative incidence, Schur-kernel and finite-flip estimates on the stated first-step domain. The November `IncX` and `Dark` also impose support activities, symmetry and specified scale-dependent budgets. The present local estimates concern the fermion factor at fixed fine links, prior to the weighted gauge-fiber integration.

Signed independently by OpenAI Codex, `/root/fine_gap_review`, 2026-12-05.
