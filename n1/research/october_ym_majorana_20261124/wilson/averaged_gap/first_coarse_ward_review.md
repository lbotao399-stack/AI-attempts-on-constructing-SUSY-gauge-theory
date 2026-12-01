# Independent review of the first retained Ward rows

Issue 149, first ratio-three physical fermion block. OpenAI Codex, distinct review against input `1dec2f734acd24323f1c1f3977eba4dd7d88e57f`. The [one-step Ward estimate](first_coarse_ward.md) admits the fine-time exponent $a=\log(51/49)$ uniformly throughout $|m|\le1/2592$.

**Gaussian normalization and source order.** With fine Wilson matrix $D=D_W(m)$ and the original centered block $Q=Q_1$, write $L=D+Q^*Q$, $G=L^{-1}$ and $D_1=3I-3QGQ^*$. The joint matrix before charge multiplication has diagonal blocks $L,3I$ and off-diagonal blocks $-\sqrt3Q^*,-\sqrt3Q$. Eliminating the coarse block first gives $D$. Its Pfaffian in oriented coarse measure contributes $3^{6V_c}$, where $V_c=(N/3)^4$. Eliminating the fine block first gives $D_1$. Both triangular changes have determinant one. With $P_X=\operatorname{Pf}(C_X X)/\operatorname{Pf}(C_X)$ on each space, taking the fine–fine inverse block and multiplying by $P_D$ gives
$$
 P_DD^{-1}=P_D G+3^{1-6V_c}P_L GQ^*(P_{D_1}D_1^{-1})QG .
$$
Stripping the common rightmost $C_D^{-1}$ leaves the same $G$ on both sides of the coarse cofactor. Each cofactor is polynomial in its charged matrix entries. Varying the mass through nonsingular values proves the identity also at physical zeros where $L$ stays invertible. Only the one-step Gaussian translation is used. It holds for the all-shortest-path $Q$ even when $QQ^*\ne I$. [Physical kernels (2)–(3)][centered] · [Source, inverse and Pfaffian identities (6)–(8)][block]

**A sharper three-cell variance.** With an endpoint uniform in $\{-1,0,1\}^4$, choose a uniform permutation of its nonzero signed directions. Write $Y_j$ for the difference of the two endpoint spinors of step $j$, parallel transported along the prefix to the root, and set it to zero beyond the path length. Let $E_j$ be the sum of squared covariant differences over the outward edges at depth $j$. For the four depths the counts of endpoints reaching the depth and the counts of edges are respectively
$$
 (n_1,n_2,n_3,n_4)=(80,72,48,16),\qquad
 (b_1,b_2,b_3,b_4)=(8,48,96,64).
$$
Every length-$j$ prefix has the same weight conditional on reaching any given depth $l\ge j$, by signed coordinate permutations. Hence the chance of reaching $l$ conditional on that prefix is $n_l/n_j$. Unitary transport and the same symmetry of sampled edges give $81\,\mathbb E\|Y_j\|^2=(n_j/b_j)E_j$. Cauchy–Schwarz on paths reaching $l$ gives, for $j\le l$,
$$
 81\,|\mathbb E\langle Y_j,Y_l\rangle|
 \le n_l\sqrt{E_j E_l/(b_jb_l)} .
$$
This uses only the geometry of the random path and holds pointwise in all link variables. Put $T_{jl}=n_{\max(j,l)}$ and write $v_j=\sqrt{E_j/b_j}$. The leading principal minors of $(47/4)\operatorname{diag}(b_1,b_2,b_3,b_4)-T$ are $14,1704,342720,56119296$. All are positive. With $W_C$ the internal Wilson kinetic energy of the three-cell $C$, twice $W_C$ is the sum of the four $E_j$. The transported endpoint variance is bounded by its mean squared distance from the root spinor. Consequently
$$
 \|x_C\|^2-\|(Qx)_C\|^2
 \le 81\,\mathbb E\|Y_1+Y_2+Y_3+Y_4\|^2
 \le v^T T v\le (47/2)W_C.
$$
The thermal seam is a unitary sign in each transport. Summing over the cells and restoring the nonnegative intercell bonds yields $\operatorname{Re}D\succeq(m+c)I-cQ^*Q$ with $c=2/47$. [Original edge and site normalization](anchor_complement.md)

**Fine temporal tilt.** Write $f$ for periodic fine-time distance from the source and set $B=Q^*Q$. On each cell let $K$ be $af$ minus its midrange. The weighted temporal hopping differs from the original hopping by norm at most $e^a-1$, since the two opposite shifts have orthogonal input and output spin projections. Spatial hopping commutes with the weight. The even-commutator estimate on $B-I/2$ in the main calculation costs $\sinh^2 a$, giving the following tilted real floor already at $a=\log(26/25)$:
$$
 2/47-1/2592-1/25-\sinh^2(\log(26/25))
 =8085211/12867660000 .
$$
For a stronger rate, the exact Hermitian part of the tilted Gram is
$$
 (\cosh K) B (\cosh K)-(\sinh K)B(\sinh K).
$$
On each of the 81 endpoints the coefficient of $Q$ is $1/9$ times an average of unitary transports and thus has norm at most $1/9$. Cauchy–Schwarz bounds $\|Q\sinh K\|^2$ on that cell by the average of $\sinh^2 K$ on all its sites. Each of the three time layers has 27 sites. If $f$ has range two on these layers, its centered values are $-1,0,1$ up to reversal. Otherwise $\|K\|\le a/2$. Since $\sinh^2(a/2)\le\sinh^2(a)/4$, the average in both cases is at most $2\sinh^2(a)/3$. For $u=Qx$ and $v=Q(\cosh K-I)x$, completing the square gives
$$
 \|u+v\|^2-c\|u\|^2
 =(1-c)\|u+v/(1-c)\|^2-\frac{c}{1-c}\|v\|^2 .
$$
Thus at $a=\log(51/49)$ the uniform floor of $\operatorname{Re}(e^{af}L e^{-af})$ is at least
$$
 c-1/2592-(e^a-1)-\tfrac23\sinh^2a-\frac{c}{1-c}(\cosh a-1)^2
 =4438159/15654135840>0 .
$$
The first inverse between two entire sheets at fine distance $t$ therefore has norm at most $(15654135840/4438159)(49/51)^t$.

**Two original histories.** At $t=N/3$ each contact row divided by its own signed vacuum costs a polynomial times $e^{-at}Z_{\rm abs}/Z_m$ also after a centered shift by one. Each full row in those units costs a polynomial times $e^{-Mt}$, with $M=\log(2593/2592)$ at $m=1/2592$ and $M=0$ for the speed-$N$ bound at $m=\pm12/(25\beta)$. At fixed positive mass the fieldwise inverse estimate and positive oriented measure give this bound for every positive terminal likelihood retaining nonzero vacuum density. At running mass use the absolute minor and absolute-to-signed vacuum estimates in the applicable angular range for each observation. Multiplying the one-contact errors by the other full row costs $e^{-(a+M)t}$. The two-contact term costs $e^{-2at}$. In the unrestricted experiment the original tensor Wronskian $\mathcal W$ satisfies $N^{-1}\log\lambda_{\min}\mathcal W(t)\to-2M/3$ at these endpoints on $3\mid N$. The sum of the two product errors in $Z_m^2\lambda_{\min}\mathcal W(t)$ units therefore has upper logarithmic rate $-[\log(51/49)-M]/3$. The observed estimate uses $Z_m(T_1)Z_m(T_2)$ for the two actual prescriptions. Division by a Wronskian there requires a separate observed lower bound. [Endpoint Wronskian][wronskian] · [All-period running masses][angular] · [Admissible terminal likelihoods](observed_bare_angular.md)

The elimination here retains every first-coarse fermion. The [two-block elimination](retained_bad_cells_ward.md) also eliminates selected first-coarse sites and has its own inverse and its own decay rate. The remaining endpoint comparison is the signed electric and magnetic combination on the retained fermions.

[block]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1dec2f734acd24323f1c1f3977eba4dd7d88e57f/n1/research/stage30_20261124/wilson/exact_blocking.md
[centered]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md
[wronskian]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md
[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md
