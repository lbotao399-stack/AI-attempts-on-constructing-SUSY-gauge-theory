# The bond predictor and the negative-mass Neumann gap

Independent calculation for Li Botao, issue 27, based on commit `9e265c62664be6b668f73458533a6ffb99ff72e4`. Fix an arbitrary fine gauge field and the two physical centered ratio-three blocks. Throughout $-1/2592\le m\le0$, the one-step conditional Hermitian mean is uniformly positive at every outgoing stiffness $0\le z\le4$. The following gives a five-pivot certificate and separately checks the effect of changing the minimizing bond predictors. [Physical Neumann Schur form](neumann_gap_patch.md) · [Original Haar interval](conditional_coarse_gap_review.md)

## A relative Haar bound for all fine fields

Order the intermediate sites by their depth $k$ in a centered cell. Its five shells have sizes $1,8,24,32,16$. The Haar Gram $G_0$ is diagonal with site blocks $I/(81k!)$. Let $b=I_3(z)/I_1(z)$, the one-link adjoint noise mean, with $b=0$ at Haar. At fixed shared site frames write $L$ for the triangular matrix of mean incoming bonds divided by their child depth. The innovation identity gives
$$
 81G\succeq(I-L)^{-T}\operatorname{diag}(d_k I)(I-L)^{-1},
 \quad (d_0,d_1,d_2,d_3,d_4)
 =\left(1,q,q/2,q(1-b^4)/6,q^2/24\right),\qquad q=1-b^2.
$$
Its layer map from shell $k$ to $k-1$ has norm at most $b\sqrt{2(5-k)/k}$, by the $k$ parents of each site and $2(5-k)$ children of each parent. Both statements allow arbitrary predictor rotations and their mixtures. [Innovation blocks and layer norms](cell_innovations_review.md)

For an upper bound $B\ge b$, evaluate the $d_k$ at $B$ and set $a_k=B\sqrt{2(5-k)/k}$ for $1\le k\le4$. On the five shell norms, $I-L$ is dominated by the matrix with diagonal one and superdiagonal $a_k$ in column $k$. To prove $G\succeq cG_0$, subtract $c$ times the resulting squared layer norm weighted by $1/k!$ from the innovation form. Tridiagonal elimination has successive pivots
$$
 p_0=1-c,\qquad
 p_k=d_k-c\left(\frac1{k!}+\frac{a_k^2}{(k-1)!}\right)
       -\frac{c^2a_k^2}{((k-1)!)^2p_{k-1}} .
$$
All arithmetic in this recurrence is rational. The monotonicity of $b$ and the positive Bessel series enclosures give the following bounds, with the listed integers equal to $\lfloor1000p_k\rfloor$. [Moment enclosures](certify_bloch_gap.py) · [Monotonicity](flat_threshold.md)

| Upper stiffness | $B$ | $c$ | Five pivot checks |
|---:|---:|---:|:---|
| $91/25$ | $309/1000$ | $13/40$ | $675,211,53,12,6$ |
| $37/10$ | $157/500$ | $8/25$ | $680,210,51,9,3$ |
| $4$ | $171/500$ | $29/100$ | $710,210,54,14,8$ |

Positivity of the pivots proves the relative Haar bound. It survives averaging the shared frames because its right side is deterministic.

## Fine kinetic energy and the full mass cap

For each table row put $t=c/(243+c)$. Completing the intermediate square in $\|Q_1 x-\sqrt3 y\|^2+c\langle y,G_0 y\rangle$ leaves the fine first-block penalty $c/(243k!+c)\ge t/k!$ at depth $k$. The completed square also leaves at least $3\|y-(3I+cG_0)^{-1}\sqrt3 Q_1 x\|^2$. The norm squared lost on replacing the first-block output by its fine three-cell data is at most $49/4$ times the sum of internal squared covariant differences. Thus the loss in kinetic coefficient is at most $49t/4$ in units of this edge sum. [Path variance](anchor_complement.md)

The fine scalar potential $t/k!$ has maximum $t$ and mean $t/3$ because $1+8+24/2+32/6+16/24=27$. Within one nine-cell apply the scalar Neumann inequality to the norms $f_i=\|x_i\|$ about their mean $\bar f$. Its Poincaré constant for the sum of squared edge differences is less than $9$. Also $|\nabla f|\le\|\nabla_Ux\|$. Using $f_i^2\ge(39/40)\bar f^2-39(f_i-\bar f)^2$, the potential is bounded below by $(39/40)(t/3)\|x\|^2$ minus at most $9[(39/40)t/3+39t]$ times the covariant difference sum. In every table row,
$$
 \frac{49t}{4}+9\left(\frac{39t}{120}+39t\right)<\frac12,
 \qquad \delta=\frac{39t}{120}-\frac1{2592}>0 .
$$
The joint form therefore dominates $\delta\|x\|^2$ plus the completed square above. Since $\|(3I+cG_0)^{-1}\sqrt3 Q_1\|\le1/\sqrt3$, the squared triangle inequality gives the following lower bounds on each Neumann Schur cell $S_C$ and hence on the global conditional mean. [Passage to the physical first Schur vector](neumann_gap_patch.md)

| Stiffness interval | $\delta$ | $S_C\succeq(3\delta/2)I$ |
|---:|---:|---:|
| $0\le z\le91/25$ | $6091/126139680$ | $6091/84093120$ |
| $0\le z\le37/10$ | $3281/78835680$ | $3281/52557120$ |
| $0\le z\le4$ | $503/315303840$ | $503/210202560$ |

The [weighted shell certificate](check_full_cap_noise_gap.py) retains separate potentials at the five depths. I checked its covariance improvement at depth three: for each shortest path the other five share, respectively, $1,1,0,0,0$ edges. Bounding their cross moments by $b^4,b^4,b^6,b^6,b^6$ gives $\mathbb E[T^TT]\succeq(1-2b^4-3b^6)I/6$ there. Subtracting the target from the intermediate diagonal may yield a negative local potential. Its first-block term is still bounded below by that potential times the fine norm because $Q_1$ is a contraction. Replaying the rational check gives the respective Schur bounds $1/3200,1/3650,1/6000,1/80000$ through stiffnesses $91/25,37/10,4,89/20$.

## Changing only the bonded predictor law

Rotate one minimizing connector frame so that the weighted mean quaternion is $rI$. Put $\eta=1-r^2$. For the fallback quaternion $q'$ one has $\mathbb E|q'-rI|^2=\eta$. Expanding its adjoint action on an imaginary quaternion $v$ gives
$$
 \mathbb E[q'v(q')^*]-v=-\eta v+\mathbb E[(q'-rI)v(q'-rI)^*],
 \qquad \|\mathbb E\operatorname{Ad}(q')-I\|\le2\eta .
$$
If $X=\operatorname{Ad}(q')-I$, then $\|\mathbb E X^TX\|\le4\eta$. For any real color matrix $A$, Cauchy–Schwarz on unit vectors gives $\|\mathbb E X^TAX\|\le4\eta\|A\|$. Thus the expected conjugation of $A$ differs from $A$ by at most $8\eta\|A\|$. For a skew matrix, conjugation acts on its axial vector by a rotation, giving $2\eta\|A\|$. The same bounds hold with $q'$ inverted. The scalar part of $A$ is fixed. Applying the central class-noise average, whose spin-two eigenvalue is $d=I_5(z)/I_1(z)$ with $0\le d\le b$, now costs at most $(2b+6d)\eta\|A\|$ for a repeated bond. A singly occurring bond costs $2b\eta$. [Forward and inverse noise averages](cell_innovations.md)

Keep the physical shared site frames fixed. On two shortest paths with common root, cancel their identical prefix. Let $u$ be the remaining number of singly occurring edges and $s$ the number of remaining repeated edges. Integrating the singles first and telescoping the bond laws one bond at a time gives
$$
 2\eta_{\rm cut}\,b^u\,[u+(b+3d)s],
$$
where $\eta_{\rm cut}$ bounds $1-r^2$ on the minimizing branch. A common edge after a rejoining point yields a conjugation around the intervening matrix; one may condition on all other repeated edges. Distinct bonds are independent only after the shared frame choice. At $z=0$ both Grams equal $G_0$.

I enumerated all $633^2=400689$ ordered path pairs by unordered endpoint labels for the edges, with weight $1/(81i!j!)$ for paths of lengths $i,j$. The only pairs with $u=0$ are identical. Grouping by endpoint shells gives a five-row nonnegative matrix after each row sum is divided by its shell size. At $z=91/25$, use $b\le3081/10000$, $d\le403/10000$ and the positive shell vector $(1000000,661558,369904,180869,78840)$. The largest weighted row sum in $\eta_{\rm cut}$ units is below $239/2500$. At $b=d=1$ the vector $(432531,547249,693980,846596,1000000)$ gives $121974832/11678337<52223/5000$. For the original symmetric block difference the weighted Schur test gives the same norm bounds. Since $S_C$ depends additively on the Gram, each bound transfers with coefficient one. A uniform $1/64$ conclusion at $91/25$ from this comparison requires a fallback certificate above $1/64$ by the stated error. [Path-pair replay](check_predictor_cut_gram.py)
