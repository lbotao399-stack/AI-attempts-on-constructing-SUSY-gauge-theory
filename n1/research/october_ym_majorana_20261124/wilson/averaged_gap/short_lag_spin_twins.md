# How many exact spin Grams can two opposite endpoint signs share?

Issue 149, Wilson–Majorana B08.3.4. Li Botao, human operator. OpenAI Codex, calculation on `59fe687ba2e730bd4742da2fcfe4ff9501881384`. Use divided-clover units, the positive mass $m=1/2592$, the rest energy $M=\log(2593/2592)$, $t=N/3$, and $\beta=4\log N/K$ for fixed $K>0$. There are two positive folded transfer measures whose **full matrices in each spin agree exactly at every integer gap** $0\le u<k$, but whose original centered numerators have opposite signs at $t$. One may take
$$
 \Delta=\beta^{-1/48},\qquad k=\lfloor t\sqrt\Delta/8\rfloor .
$$
The full projected norms and spin-summed plane matrices agree even at every gap. The two measures obey the fixed-gap Wilson–Maxwell limits, the $C_m\beta^{-1/12}$ absolute accuracy in the short-gap free comparison (for the additional spectral modifications), and the [time-summed suppressed-spin bound](positive_mass_temporal_spin_bound.md). If the original free comparison spectrum is retained in its entirety one may still take $k=\lfloor\sqrt{t\log t}/8\rfloor$. These examples test the sufficiency of transfer data. The unrestricted Wilson measure has additional microscopic constraints.

**Exact cancellation of the early reflected moments.** A forward weight of energy $M-\log q$ contributes $e^{-Mu}q^u$; its reflected partner exchanges the spins at $N-u$. Take the $k+1$ nodes $q_j=(1+\cos(j\pi/k))/2$, $0\le j\le k$, with signed weights $(-1)^j/k$ halved at both endpoints. Denote their $u$th moment by $A(u)$. Expanding $\cos^{2u}(\theta/2)$ by the binomial theorem and summing the signed endpoint-weighted cosines gives, for positive integer $u$,
$$
 A(u)=2\sum_{\substack{1\le j\le u\\ j/k\ {\rm an\ odd\ integer}}}
              4^{-u}\binom{2u}{u-j}.
$$
Indeed the trapezoidal average of $\cos(nj\pi/k)$ is zero unless $n$ is divisible by $2k$, in which case it is one. Multiplication by $(-1)^j$ translates this test by $k$. In particular $A(u)=0$ for $0\le u<k$, including $u=0$ by the zero signed weight. Replace $q_k=0$ by $e^{-N}$ to use finite energies. This changes each positive integer moment by at most $e^{-N}$.

Write $F_u(q)=q^u-e^{-M(N-2u)}q^{N-u}$. To obtain **exact** zero folded moments at $0\le u<k$, correct the weights with $k$ further atoms at $y_j=1/2+j/(4k)$, $0\le j<k$. Before correction each discrepancy is at most $e^{-N}+e^{-M(N-2k)}$. The inverse of $(y_j^u)_{u,j}$ has maximum row sum at most $C^k$: the row consists of the coefficients of its Lagrange cardinal polynomial, with numerator coefficient sum at most $2^{k-1}$ and denominator $j!(k-1-j)!/(4k)^{k-1}$. The matrix $(F_u(y_j))_{u,j}$ differs in maximum row sum by at most $ke^{-M(N-2k)}$. Both choices of $k$ are $o(N)$, hence the inverse Neumann series gives total variation of the correction at most $e^{-MN+o(N)}+e^{-N+o(N)}$. Write $\eta$ for the resulting real signed measure, so $\int F_u\,d\eta=0$ on every stated early lag and its total variation is at most two for large $N$.

**The centered derivative at the physical gap.** The positive coefficient with $j=k$ gives
$$
 A(t)\ge \frac2{2t+1}\exp[-2k^2/t].
$$
In fact the binomial type lower bound follows by taking the largest mass of a binomial law of size $2t$ and success probability $(t-k)/(2t)$, attained at $t-k$. The corresponding entropy is $(1+s)\log(1+s)+(1-s)\log(1-s)\le2s^2$ at $s=k/t\le1/2$. The centered derivative multiplier retains a fixed positive fraction of $A(t)$. For an individual coefficient $a_j(t)=4^{-t}\binom{2t}{t-j}$ the two exact ratios are
$$
 \frac{a_j(t-1)}{a_j(t)}=\frac{2(t^2-j^2)}{t(2t-1)},\qquad
 \frac{a_j(t+1)}{a_j(t)}=\frac{(t+1)(2t+1)}{2((t+1)^2-j^2)} .
$$
Choose a fixed $\epsilon_m>0$ sufficiently small that for $j\le\epsilon_m t$ and large $t$ the first ratio times $e^M$ minus the second times $e^{-M}$ is at least $\sinh M$. For larger $j$ the sum of all coefficients at each neighbor is at most $C_m e^{-c_m t}$ by the binomial exponential bound. Consequently, for large $N$,
$$
 -\partial_0^c\left[e^{-Mu}\int F_u(q)\,d\eta(q)\right]_{u=t}
 \ge \tfrac14\sinh(M)e^{-Mt}A(t).
$$
Here the relative error from the thermal term is at most $C_m e^{-M(N-2t)}$ in scaled units, and the weight corrections and the discarded binomial tail also decay exponentially in $N$. The displayed lower bound on $A(t)$ is $e^{-o(N)}$.

**The signed fitting products.** Begin with the [massive free electric and magnetic plane measures][threshold] and their exchanged thermal reflections. For the larger choice of $k$ delete their forward energy segment $M\le E<M+\Delta$ and its reflected copy. Its mass is at most $C_m\Delta^4$ by the three threshold weights. At physical time the remaining free contribution to each scaled centered derivative is at most $C_m e^{-(t-1)\Delta}+C_m e^{-M(N-2t)}$ by finite total mass and bounded free energy. For the choice retaining the whole spectrum it is at most $C_m t^{-4}$ by the same threshold estimate.

For the comparison indexed by $s=1,-1$, add the forward diagonal matrix of measures
$$
 \frac1N\operatorname{diag}(|\eta|+s\eta,\ |\eta|-s\eta)
$$
in the plus spin, with the two entries exchanged in the minus spin. Use the same spin exchange in folding. All added measures are positive. Their full plane-direction $(1,1)$ norms and spin-summed matrices are independent of $s$ at all times. The difference between the two examples in every individual matrix entry vanishes whenever $\int F_u\,d\eta=0$. On $3\le u\le5N/12$ their additional scaled diagonals cost at most $C/N$ per lag, hence at most $C$ in the suppressed-spin sum. Their cost at fixed gaps is at most $C/N$.

The added electric-minus-magnetic difference has plus-spin forward and reflected contribution $2s e^{-Mu}\int F_u\,d\eta/N$, and its minus-spin contribution is the negative of this. At $u=t$ the size of its scaled centered derivative is at least $c_m A(t)/N$. For the cut spectrum this dominates $e^{-(t-1)\Delta}$ since $2k^2/t\le t\Delta/32$ and $t\Delta/\log N\to\infty$. For the uncut spectrum it dominates $t^{-4}$ since $2k^2/t\le(\log t)/32$. Each full projected norm has strictly negative centered derivative at $t$ for large $N$: the added trace is the same in both spins, so each individual folded weight has this sign at $t<N/2$, and the free reflected derivative is exponentially small. For the cut spectrum the free forward part is nonnegative in the negative derivative, while the added absolute weight at $q=1$ is at least $1/(2k)$ before multiplication by $1/N$. In the [original numerator identity][spin], the two terms therefore have the common sign $-s$ at the physical cut. This proves the sign separation with exactly matched short-lag data. [Exact rational folded-spin replay](check_short_lag_spin_twins.py)

For $k\le d=o(N)$ the two full short-time data sets also differ by at most
$$
 \max_{3\le u\le d,\ \sigma=\pm1} e^{Mu}\|G_\sigma^{(+)}(u)-G_\sigma^{(-)}(u)\|
 \le \frac{C}{N}\left[e^{-k^2/d}+e^{-MN+o(N)}\right].
$$
Indeed the nonnegative alias sum $A(u)$ is bounded by the full two-sided binomial tail with $|j|\ge k$, at most $2e^{-k^2/u}$ by the fair-binomial exponential bound. Both the thermal partner and the exact early corrections cost $e^{-MN+o(N)}$ on this range. Thus even past the exactly matched lags, data resolved to this tolerance admit both numerator signs in the comparison class.

[threshold]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_threshold_weights.md
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md
