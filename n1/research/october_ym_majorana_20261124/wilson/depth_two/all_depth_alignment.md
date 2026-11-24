# All-depth physical interface estimates and small singular counts

Take the complete positive scalar history of [the arbitrary-depth entropy bound](entropy_all_depths.md), with $m\ge0$, fine inverse coupling $\beta$, and arbitrary positive incoming stiffnesses $t_l$ at the intermediate levels $1\le l<j$. The final gauge is integrated, with zero final fermion and zero original sources. Let $V_l=V/81^l$ count the sites at level $l$, and let $E_l=\sum_p(1-\operatorname{tr}_{\bf2}U_{l,p}/2)$ denote the actual Wilson plaquette energy of that level's field. There is no separate Wilson energy factor at levels $l>0$.

## All transitions in the physical entropy budget

At an edge of level $l$, write $s_{l,e}V_{l,e}$ for its incoming quaternion path mean and $u_{l,e}$ for the fundamental chord between its new link and the unit polar part $V_{l,e}$; choose a unit value arbitrarily at zero mean. Set $X_l=\sum_e s_{l,e}u_{l,e}^2$. For the original normalized gauge transition before the Pfaffian tilt, at any fixed incoming field,
$$
 \mathbb E\exp(t_l s_{l,e}u_{l,e}^2/4)\le 2^{3/2}.
$$
Indeed, for $t_l s_{l,e}>0$ the radial chord law has density equal, up to normalization, to the three-dimensional Gaussian radial density $x^2 e^{-t_ls_{l,e}x^2/2}$ times the decreasing factor $\sqrt{1-x^2/4}\,\mathbf1_{0\le x\le2}$ (extended by zero). The covariance of an increasing and a decreasing function under a probability is nonpositive, by averaging the product of their differences on two independent samples. The expectation is thus bounded by the Gaussian ratio $2^{3/2}$. At $s_{l,e}=0$ the integrand equals one. The conditional edges factor in the original transition, and there are at most $\sum_{l\ge1}4V_l=V/20$ such edges. Repeated conditional integration gives a bound $2^{3V/40}$ on the joint inserted exponential under the original sequence of positive kernels at fixed fine field.

In the full physical numerator bound its compressed Pfaffian by $(m+9)^{6V}$, and drop the residual fine weight $e^{-\beta E_0/2}\le1$. For the physical denominator use the trial lower bound from the [entropy proof](entropy_all_depths.md). Its constants are independent of the intermediate fields. With
$$
 B(\beta)=\frac{13}{16}+6\log512+4\log(3\pi)+12\log256
                  +12\log(1+\beta)+\frac3{40}\log2
$$
this proves
$$
 \mathbb E_{\rm phys}\exp\!\left(\frac\beta2 E_0+
                  \frac14\sum_{l=1}^{j-1}t_l X_l\right)
 \le e^{VB(\beta)}.                                                \tag{1}
$$
In particular each nonnegative term and the sum in (1)'s exponent satisfy their corresponding Jensen and exponential Markov bounds. The intermediate physical fields have not been treated as independent.

## Plaquette propagation

Write $W_{l,e}$ for the incoming straight triple, $f_{l,e}$ for its fundamental chord from the new link, and $d_{l,e}$ for their adjoint operator distance. The quaternion identity and filling estimate used in the [two-step proof](physical_alignment.md) apply on every incoming lattice. Their squared fundamental and adjoint forms respectively give
$$
 \sum_e f_{l,e}^2\le4 X_l+112 E_{l-1},\qquad
 \sum_e d_{l,e}^2\le16 X_l+448 E_{l-1}.                          \tag{2}
$$
For the fundamental inequality divide the adjoint proof's real chord bound by four before applying the adjoint Lipschitz map. If $s_{l,e}<1/2$ the squared fundamental chord is at most $4$ and its incoming path discrepancy $h_e>1$.

A straight-triple coarse plaquette bounds a $3\times3$ array of incoming plaquettes. Its exact boundary is an ordered product of nine conjugated plaquettes. Cauchy–Schwarz costs nine. Distinct coarse plaquettes of this array family use disjoint incoming faces of their common orientation, including multiplicities under periodization on compatible tori. Thus the sum of straight-plaquette squared chords from identity is at most $18E_{l-1}$. Replacing the four edges of each such boundary by the actual coarse ones costs at most four times the sum of their four squared differences; a positive edge is incident to six oriented positive-plane plaquettes in four dimensions. Consequently the sum of the squared plaquette changes is at most $24\sum_e f_{l,e}^2$. The squared triangle bound, including the factor $1/2$ in $E_l$, now gives the pointwise estimate
$$
 E_l\le2706 E_{l-1}+96 X_l.                                       \tag{3}
$$

## Comparison of all source rows

For the fine sites of any final cell $B$ the actual row $Q_j\cdots Q_1$ is a normalized average of $81^j$ transported spin-color values. Its physical precision is $k_j=2/(3^j-1)$. Replace each intermediate forest edge recursively by its incoming straight triple, for comparison only. A resulting fine path has length at most $L_j=4(3^j-1)$ and stays in $B$. The number of intermediate substitutions along any initial path is at most
$$
 M_j=8\sum_{l=1}^{j-1}\sum_{k=0}^{l-1}3^k=2\cdot3^j-4j-2.
$$
At each given level the segments expanded from higher levels and the new segments for that level are monotone positive-coordinate paths from the block root towards the site in its covering cell. A directed edge at that level is therefore used at most once per site path. Spin signs agree on replacing an edge by its straight triple.

The squared difference of the row operators is bounded by the average of the squared differences of the individual path transports. Telescoping successive substitutions and using Cauchy–Schwarz, that average is bounded by
$$
 D_B=M_j\sum_{l=1}^{j-1}\sum_{e\;\mathrm{interior\ to}\;B}d_{l,e}^2 .
$$
Use only edges of the internal nested lattice at the given level; different final cells then have disjoint interior edges. With $Q_{\rm fine}$ the comparison row, the same root-value variance argument as at depth two gives
$$
 \|\psi\|^2-\|Q_{\rm fine}\psi\|^2
 \le2\Lambda_j\operatorname{Re}(\psi,D_W(0)\psi),
 \qquad \Lambda_j=81^j L_j .
$$
On each block with $D_B>1/4$ add $k_j Q_{{\rm fine},B}^\dagger Q_{{\rm fine},B}$ to the physical matrix for a singular-count estimate. Compare the resulting matrix with the hybrid matrix using the actual rows on $D_B\le1/4$ and comparison rows elsewhere. The former exceeds the latter in Hermitian real part. Since $1/\Lambda_j\le k_j$, the variance proof yields a hybrid lower bound $m+1/(4\Lambda_j)$. Each added projection has rank at most twelve. The dimension argument from the two-step proof gives, with $N_j$ the number of actual fine singular values strictly below that cutoff,
$$
 \frac{N_j}{12V}
 \le\frac1V\#\{B:D_B>1/4\}
 \le\min\left\{81^{-j},\frac{4M_j}{V}
                          \sum_{l=1}^{j-1}\sum_e d_{l,e}^2\right\}.            \tag{4}
$$
The real one-step gap already makes $N_1=0$. There is no replacement of a physical row in the history measure.

For $j\ge2$ write $H_j=\sum_{q=0}^{j-2}2706^q$. Iteration of (2)–(3) gives the deterministic bound
$$
 \sum_{l=1}^{j-1}\sum_e d_{l,e}^2
 \le H_j\left[448 E_0+43024\sum_{l=1}^{j-1}X_l\right].
$$
Indeed $16+448\cdot96=43024$, and $H_j\ge1$. Put $t_{\min}=\min_{1\le l<j}t_l$. Applying Jensen to (1) gives
$$
 \frac{\mathbb E_{\rm phys} N_j}{12V}\le
 \min\left\{81^{-j},\,
   4M_jH_j B(\beta)\left[\frac{896}{\beta}+\frac{172096}{t_{\min}}\right]
                 \right\}.                                        \tag{5}
$$
In particular $M_j\le2\cdot3^j$, $H_j\le2706^j$. Taking the weighted geometric mean of the two bounds in (5) with
$$
 \gamma=\frac{\log81}{\log81+\log8118}
$$
cancels their depth factors and yields
$$
 \frac{\mathbb E_{\rm phys} N_j}{12V}\le
 \min\left\{1,\left(\frac{1383936\,B(\beta)}{\min(\beta,t_{\min})}
                      \right)^{\gamma}\right\}.                    \tag{6}
$$
This is uniform over all finite compatible volumes, all depths and $m\ge0$ at the displayed **depth-dependent spectral cutoff**. Along a family with $B(\beta)/\min(\beta,t_{\min})\to0$ the low-singular fraction tends uniformly to zero. The statement neither excludes individual small singular values nor gives inverse moments on arbitrary complex source insertions.
