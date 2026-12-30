# Why one first crossing suffices

Work first on an arbitrary finite square matrix with $h_i\ge0$ the eigenvalues of its normal square. For an integer $p\ge1$ and $t>0$ write $z=t^{2p}$ and

$$
w_t(U)=z^{|U|}\prod_{i\notin U}h_i^p,\quad
e_k(t)=\sum_{|U|=k}w_t(U),\quad
T_q(t)=\sum_{0\le k\le q}e_k(t),\quad
P(t)=\prod_i(h_i^p+z).
$$

By the [original expansion](../mass_gap_u04_chiral_defect_20261230/WardDefectRetain.lean), $P(t)=\sum_U w_t(U)$. The weights divided by $P(t)>0$ are the independent inclusion law with probabilities $z/(h_i^p+z)$. This auxiliary finite subset calculation is pointwise in the matrix. No independence is assumed between gauge links or between eigenvalues.

## Exchange and two different shifts

Take $s>0$ with $s^{2p}=Lz$, set $r_i=s^{2p}/(h_i^p+s^{2p})$, $S_p(s)=\sum_i r_i$. When $i\notin U$,

$$
w_t(U) r_i = L w_t(U\cup\{i\})(1-r_i).
$$

This [exchange](WardAdaptiveExchange.lean) remains valid when $h_i=0$. Split according to membership of $i$, then exchange absent and present terms. For any real function $f$ on subset sizes the [weighted identity](WardAdaptiveFlux.lean) is

$$
S_p(s)\sum_U w_t(U) f(|U|)
=\sum_U w_t(U)\sum_{i\in U}
\left[r_i f(|U|)+L(1-r_i) f(|U|-1)\right].
$$

Three choices of $f$ are useful.

* For $s=t$, $f=1$, this is the first moment. If $S_p(t)\le q$, at most $q/(q+1)$ of the total weight is above degree $q$. Equivalently $P(t)\le(q+1)T_q(t)$. See [the lower tail](WardAdaptiveTail.lean).
* For $f$ the indicator of size $k$, $S_p(s)\ge q$ implies $(q-k)e_k(t)\le L(k+1)e_{k+1}(t)$ for $k<q$. Starting at $e_q$ gives $e_k(t)\le\binom qk L^{q-k}e_q(t)$ and $T_q(t)\le(1+L)^q e_q(t)$. See [adjacent degrees](WardAdaptiveLayers.lean) and [the decreasing induction](WardAdaptiveBinomial.lean).
* For $s=t$, $f$ the indicator of sizes through $k$, each inner sum is at most $(k+1)\mathbf1_{\{|U|\le k+1\}}$. This proves the [factorial moment estimate](WardAdaptiveInsertion.lean) detailed in [the applications](moments.md).

## Crossing

For $b^{2p}=H t^{2p}$, $H\ge1$, coefficients of degree $k$ scale by $H^k$. Hence $T_q(b)\le H^q P(t)$. If $S_p(t)\le q\le S_p(s)$ also holds, then

$$
H^q P(t)\le (q+1)(1+L)^q H^q e_q(t)\le (q+1)(1+L)^q T_q(b).
$$

See [rescaling](WardAdaptiveRescale.lean). These inequalities require no sorted singular values and no assumptions about gaps.

Use $p=2$, $q=16$, $t=t_j=b\,2^{-j/4}$ on [the finite grid](WardAdaptiveGrid.lean). Take the first $j$ with $S_2(t_j)\le16$. For $j>0$ the preceding radius $s=t_{j-1}$ has $L=2$ and $S_2(s)>16$. Here $H=2^j$. Taking eighth roots gives the [two-sided pointwise comparison](WardAdaptiveCrossing.lean)

$$
R(b)\le4^j \rho_2(A,t_j)\le 13 R(b),\qquad 17\cdot3^{16}<13^8.
$$

At $j=0$ use only $P(b)\le17 T_{16}(b)$, which includes equality at the count threshold. The constants are absolute. They do not accumulate from earlier scales.

On admitted gauge configurations the [mass floor](../mass_gap_u04_chiral_defect_20261230/WardDefectFloor.lean) gives $h_i\ge m^2$ for $0<m\le1$. Thus $S_2(t_J)\le N b^4/(2^Jm^4)$. A finite $J$ with this bound at most 16 [always exists](WardAdaptiveStop.lean). For any larger $J$ the first index is unchanged. An arbitrarily small positive $m$ is permitted. The search termination proof uses positivity of $m$ and does not assert a uniform last grid index as $m$ decreases.
