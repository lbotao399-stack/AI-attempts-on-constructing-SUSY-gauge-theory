# A finite sign test for the original Ward numerator at the running stiffness

Wilson–Majorana B08. Human operator Li Botao, OpenAI Codex. Use the [November marked-density prescription][qcd] and [marked partition reading][su5]. Fix $N\ge36$, $3\mid N$, $t=N/3$, and bare mass in the original cap. Let $F$ be the real **undivided** two-history polynomial for either original determinant, with the centered derivatives, the full spatial sums and the two independent Pfaffian cofactors. Write $I(F)$ for its integral over product Haar in the two histories with their original Wilson weights, before dividing by any partition. This section gives an interval for $I(F)$ in terms of three finite sums with positive integration weights. It applies in particular to $N=36$, $m=-1/2592$, $\beta=4\log36$.

For a plaquette of fundamental half-trace $q$, the Wilson weight is $w(q)=e^{-\beta(1-q)}$. For nonnegative integer $d$ put
$$
 w_d(q)= e^{-2\beta}\sum_{j=0,\;\mathrm{Taylor\ orders}}^d
               \frac{[\beta(1+q)]^j}{j!}.
$$
The relative deficit $1-w_d/w$ is the upper tail above $d$ of a Poisson variable of mean $\beta(1+q)$. This tail increases with its mean, by differentiating the finite complementary series. Write $\alpha$ for the tail at $2\beta$. For the product of all $12N^4$ plaquette factors in the two histories, the relative deficit lies in $[0,\eta]$ with $\eta=12N^4\alpha$. This pointwise comparison holds on every original gauge field, including configurations with zero or negative Pfaffian.

Use the finite product sums $I_d(F),I_d(F^2),I_d(1)$ specified below with the weights $w_d$. For $\eta<1$,
$$
 |I(F)-I_d(F)|\le
 \frac{\eta}{1-\eta}\sqrt{I_d(1) I_d(F^2)} .                        \tag{1}
$$
Indeed, after extracting the product of $w_d$, the remaining error multiplier is between zero and $\eta/(1-\eta)$. Cauchy–Schwarz in this positive measure gives (1), retaining the signs inside $F$. The first factor in the square root is the polynomial-weighted pure gauge mass of the two histories. The original signed Majorana partition, when needed for the physical ratio, is tested by applying the one-history version to its own Pfaffian polynomial.

There is a sharper one-sided interval at the same computational cost:
$$
 I_d(F)+\frac{\eta}{2(1-\eta)}
  \left[I_d(F)-\sqrt{I_d(1)I_d(F^2)}\right]
 \ \le\ I(F)\ \le\
 I_d(F)+\frac{\eta}{2(1-\eta)}
  \left[I_d(F)+\sqrt{I_d(1)I_d(F^2)}\right].                        \tag{2}
$$
Subtract half the bound on the error multiplier, apply Cauchy–Schwarz to the centered multiplier, and add its known constant contribution back. In particular $I_d(F)<0$ and
$$
 (2-\eta)^2 I_d(F)^2>\eta^2 I_d(1)I_d(F^2)
$$
suffice for the strict original lower-side sign. All three inputs in this inequality are finite sums. For fixed $N,\beta,m$ with $I(F)\ne0$, the sign test in the appropriate direction eventually succeeds as $d$ increases: Haar integrals of $F$, $F^2$ and one converge by the pointwise weight bounds and compactness, and $\eta\to0$.

[One-history evaluation of these three moments, the degree-55 test and rigorous bounds for the full gauge normalization](single_history_ward_moments.md).

## Explicit link rule and source degree

In a single quaternion link, the [two-copy exterior-power calculation](finite_wilson_link_cubature.md) gives degree at most two in the adjoint rotation, hence degree at most four in the quaternion, for the full hopping exponential. This bound passes to every Berezin coefficient. A selected pair of original fundamental clover leaves in one history shares no edge, including at $t\pm1$. It adds at most one to the quaternion degree of a given link. Sums of such marks preserve this bound. Thus $F^2$ has degree at most ten per link even after summing all spatial sites and cross terms. Each link belongs to six plaquettes. Its degree after including all $w_d$ is at most $D=6d+10$ in each of the three integrals.

For a unit quaternion use the two complex entries $\sqrt{x}e^{i\phi}$ and $\sqrt{1-x}e^{i\psi}$. Normalized Haar has $x$ uniform in $[0,1]$ and the two phases independently uniform on the circle, by the volume element on the unit three-sphere. Use $D+1$ equally spaced phases on each circle. A quaternion monomial of degree at most $D$ is a sum of monomials in the two complex variables and their conjugates. The frequency in each phase has magnitude at most $D$. Discrete averaging therefore keeps exactly the zero-frequency terms, which are ordinary polynomials in $x$ of degree at most $\lfloor D/2\rfloor$. Use the Gauss–Legendre rule on $[0,1]$ with $\lceil(\lfloor D/2\rfloor+1)/2\rceil$ nodes, integrating every such polynomial with positive weights. Applying this rule independently on all links computes the three Haar integrals with $w_d$ exactly. The two phase grids can also be replaced by one cyclic orbit. Write $D=2l$ and $M=2l^2+2l+1$. Use the $M$ phase pairs $2\pi j(l,-(l+1))/M$, $0\le j<M$. Their annihilated-frequency lattice (frequencies with discrete mean one) has orthogonal basis $(l+1,l),(-l,l+1)$: both vectors pair to multiples of $M$ with the generator and their determinant is $M$, the index of its kernel. Indeed $l$ is coprime to $M$. The two basis vectors have $\ell^1$ length $2l+1$. All other nonzero integer combinations except their negatives have Euclidean length at least $\sqrt{2M}>2l+1$. Hence every nonconstant phase monomial of total degree at most $D$ still has mean zero. This uses $M\cdot140=21\,717\,500$ nodes at $D=556$. The original integer phases of the temporal fermion seam and its Berezin orientation are untouched. No inverse Dirac matrix enters at a singular node.

## The first cutoff and the entire running family

At the first cutoff $2\beta=8\log36<29$ and $e^{-2\beta}=36^{-8}$. For $d=91$,
$$
 \alpha\le
 \frac{29^{92}}{36^8\,92!}\frac1{1-29/93},
 \qquad 12\cdot36^4\alpha<2^{-41},
 \qquad \frac{\eta}{1-\eta}<2^{-40}.
$$
The tail bound is the first omitted term times a geometric series. The [exact arithmetic replay](check_running_stiffness_ward_cubature.py) checks these inequalities. The degree is 556 and the one-link rule has $557^2\cdot140=43\,434\,860$ nodes. The same order and nodes serve for the whole bare cap. Squaring the complete two-history polynomial accounts for all interference between terms.

For arbitrary fixed $K>0$ let $\beta=4\log N/K$ as in the physical coupling family. For any fixed requested power $s>0$, take $d+1$ at least both $48\log N/K$ and $(s+4)\log_2 N+\log_2 24$. The exponential moment bound for a Poisson variable of mean $\lambda=2\beta$ gives $\alpha\le(e\lambda/(d+1))^{d+1}\le2^{-(d+1)}$ by using tilt $\log((d+1)/\lambda)$. Hence $\eta\le N^{-s}/2$ and $\eta/(1-\eta)\le N^{-s}$. The number of states **per link** is $O_{K,s}((\log N)^3)$. The total product sum has one such factor per original link in each history. The norm in (1) and the signed finite sum at the lower endpoint have yet to be compared. No cutoff-uniform sign or score follows from the cubature degree alone.

## All Grassmann degrees after signed-vacuum normalization

At $K=1$ set $V=N^4$ and take $d+1=\lceil32V/\log N\rceil$. This gives a single positive gauge quadrature on the original $N^4$ torus for the mass cap. Its normalized one- and two-history Grassmann coefficients converge to the original normalized coefficients with an error exponentially small in $V$, uniformly in mass and degree. In each history use the canonical orthonormal fermion frame, the charge-normalized orientation, and coefficients of externally inserted generators in their given order. A bounded gauge-polynomial spectator may multiply any coefficient; use its actual link degree in the quadrature. For the two clover–gluino Ward rows their fixed spin/Clifford and spatial-sum factors are kept by linearity.

Indeed $\lambda=2\beta=8\log N$ obeys $(d+1)/(e\lambda)\ge N^3$ at $N\ge36$, since $N/(\log N)^2$ increases there and $32\cdot36/(8e(\log36)^2)>1$. The Poisson tail bound gives $\alpha\le e^{-96V}$, hence $\eta\le e^{-95V}$ for up to two histories. An undivided orthonormal source coefficient of any degree has absolute value at most $9^{6V}$ per history. It is a complementary skew minor on a subspace of the $12V$-dimensional gluino space, bounded by the product of the corresponding largest paired singular values; the Wilson operator norm is at most nine in the cap. This includes vacuum and saturated coefficients. For the true thermal vacuum the [positive transfer comparison, equations (5)–(7)][mass] gives $Z_m\ge(1+m)^{6V} Z_{\rm g}$ with $Z_{\rm g}$ the original pure partition. Consequently for either one or two histories the signed-normalized absolute integral of a single coefficient with a spectator of supremum at most one is bounded by $10^{12V}<e^{28V}$. This bound also covers the vacuum itself.

Write $Z$ for the original signed vacuum in the chosen number of histories, and $Z_d$ for its cubature with $w_d$. The pointwise relative density error gives $|Z_d/Z-1|\le\eta e^{28V}$, so $Z_d>0$. The same inequality bounds $|I_d(F)-I(F)|/Z$. Subtract the two ratios, using $|I(F)|/Z\le e^{28V}$. Then
$$
 \left|\frac{I_d(F)}{Z_d}-\frac{I(F)}{Z}\right|
 \le \frac{\eta e^{28V}(1+e^{28V})}{1-\eta e^{28V}}
 \le 4e^{-39V}.
$$
There are at most $24V$ exterior generators across the two histories. Summing these coefficient errors with weight two per inserted generator costs at most $3^{24V}<e^{27V}$ by the binomial theorem, so even this weighted sum of absolute errors is at most $4e^{-12V}$. One may choose a different polynomial gauge spectator of supremum at most one for every term if the link rule covers their degrees. For a spectator of link degree $b$, the additional per-link quadrature degree for its square is $2b$. For a bounded observable with a cutoff-dependent normalization the bound incurs that same normalization. In particular finite spatial sums and the fixed number of clover factors cost only a polynomial in $N$ in bare units. Arbitrary bounded gauge tests obey the continuous polynomial-weight error estimate; evaluating them by the finite node rule requires polynomial exactness or a proved approximation for the chosen tests. This comparison controls additive errors in the original signed-vacuum units across all Grassmann degrees. Establishing the sign of the complete finite sum or a relative margin at the physical lower endpoint remains open.

## Exact random local degrees at the physical stiffness

There is also a positive sampling representation with no Taylor truncation. Independently at every plaquette in each history draw an integer $j_p$ from the Poisson distribution of mean $2\beta$. For the observed occupancies, draw each link independently from its finite Hopf quadrature of degree
$$
  10+\sum_{p\ni e,\;\mathrm{plaquettes}}j_p ,
$$
rounding this degree up to an even integer if using the cyclic phase rule. Multiply the original bare reading by $\prod_p [(1+q_p)/2]^{j_p}$ with $0^0=1$. Conditional on the occupancies, this procedure gives the exact product Haar moment of the original polynomial times the indicated monomial. Averaging the Poisson variables gives $w(q)$ on each face and therefore exactly $I(F)$. Compactness and the bound of one on the extra weight justify the interchange even for signed cofactors. Applying the same procedure to $F^2$ and one gives their original Wilson integrals. The degree ten accommodates the square on each history.

One may instead accept each draw with probability $\prod_p [(1+q_p)/2]^{j_p}$ and repeat until acceptance. Its acceptance probability is the pure Wilson partition for the chosen number of independent histories, strictly positive. On accepted draws the expectation of every covered bare polynomial is its original **pure Wilson** normalized moment. The Pfaffian or cofactor must be included in the reading to recover the signed matter expectation. With the degree covering $F^2$, even the variance of that reading under the accepted law equals its true pure-Wilson variance. This matches a finite collection of interacting moments without a plaquette discretization error; it gives no lower bound on the signed signal-to-noise ratio.

For each fixed link, the sum of the six occupancies has the Poisson law of mean $12\beta$. Different links can share occupancies. The expected number of local states is $O((1+\beta)^3)$ by the first three Poisson moments, and a union bound on its Poisson tails controls the largest local degree. The unconditioned expected cost of proposing the links and their weights is distinct from the rejection cost of obtaining a gauge ensemble at this volume.

Distinct internal OpenAI Codex AI reviewer `transfer_review` checked the finite Haar moments, signed sign criterion, degree count, and the dependence on the absolute source bound when passing to signed-vacuum units.

[mass]: ../../team_20261124/c14/canonical_source_metric_20261125/continuation/refining_original_ward/inputs/wilson_mass_normalization.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L153-L168
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
