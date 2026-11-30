# Review of the one-cell Neumann test

Issue 149. Independent calculation by OpenAI Codex on the October Wilson–Majorana checkout at `5fa9c151c661ca413c816a2f6d820f2992510ed6`. The [one-cell estimate](neumann_gap_patch.md) applies at fixed fine field to the original conditional second lift. The earlier spatial test in [PR 207](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/376a17dd18fd5b2bacc778f0ed98f2a8ee03b77f/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/neumann_second_lift.md) applies to each sampled outgoing field, including arbitrary temporal links for its tested spatial fields. It bounds the fine spatial box spectrum, drops the outgoing Gram, and then uses the scalar temporal comparison. For a flat fine field its internal spatial ground states have eigenvalue zero. The one-cell calculation retains the conditional outgoing Gram and tests the coupled form on the full four-dimensional cell.

**Fine and intermediate spaces.** On each final cell the fine and intermediate color dimensions per spin are $3\cdot9^4=19683$ and $3\cdot3^4=243$. Write $W_C$ for the internal Wilson half-Laplacian, $Q_1$ for the first block, $G_U$ for the conditional second Gram at input $U$, and $m$ for the test mass. The internal path variance gives
$$
 W_C+Q_1^*Q_1\succeq\frac{2}{49}I,\qquad
 H_C=W_C+mI+Q_1^*Q_1\succeq
 \left(\frac{2}{49}-\frac1{2592}\right)I .
$$
For an intermediate vector $y$, the minimizing fine vector in the internal form is $\sqrt3 H_C^{-1}Q_1^*y$. Substitution gives $S_C=3I+G_U-3Q_1H_C^{-1}Q_1^*$. In the original global identity the fine vector is $x=\sqrt3 L_1^{-1}Q_1^*y$, where $L_1$ is the first physical lift. Drop the Wilson differences between cells at this vector, then minimize individually in each cell. Both block terms split by cell. With all four spin copies restored this proves
$$
 \mathbb E[\operatorname{Re} L_2\mid U]\succeq\bigoplus_C S_C .
$$
The four spin copies belong to the lower comparison. The physical $L_1^{-1}$ can mix them. Hermitian min–max bounds the closed-threshold count by the direct-sum count, including multiplicities. For the singular values of $\mathbb E[L_2\mid U]$, take the spectral subspace of the direct sum strictly above that threshold. There the norm of the image of each unit vector exceeds the positive threshold by Cauchy–Schwarz. Singular-value min–max gives the same count bound.

**Reflection.** In each coordinate label the fine sites $0,\dots,8$, with block centers $1,4,7$. The fold $i\mapsto\min(i,17-i)$ sends whole triples to triples and centers to centers. On the $18^4$ torus each internal fine bond lifts twice in the longitudinal coordinate and $2^3$ times in the transverse coordinates. Crossing bonds have equal endpoint values. The site norms and the first block square likewise lift sixteen times. A signed coordinate reflection sends each shortest outward path to a shortest path at the reflected site. As a bijection on path edges it preserves the symmetric difference for every path pair, hence every coefficient of the integrated flat Gram. Each second-cell expectation is multiplied by the same copy count in the joint form. The two-cell translation on the doubled torus has phases $0,\pi$ in each coordinate. Both occur in general, and the certified continuous Bloch estimate covers all of them. Dividing the joint inequality by sixteen and minimizing proves $S_C\succeq(33/2048)I$ for $z\ge91/25$. [Flat certificate](projective_flat_review.md)

**Closed threshold and averaging.** For the internal form at $\|y\|=1$ let $r=\|Q_1x\|$ and $c=49/2$. If the form is at most $t=193/12288$, the internal variance and positivity of $G_U$ give
$$
 (1+cm)\|x\|^2\le ct-c(r-\sqrt3)^2+r^2
 \le ct+\frac{3c}{c-1},\qquad
 \|x\|^2\le\frac{109543077}{30892160}<4 .
$$
On a good cell satisfying (4) of the one-cell estimate, the perturbation costs strictly less than $5/12288$, while $33/2048-5/12288=t$. Thus $S_C\succ tI$. At $1/64$ each bad cell can contribute at most its full intermediate dimension. The Hermitian and singular-value fractions of the conditional mean are bounded by the bad-cell fraction with coefficient one.

On every cell and throughout $-1/2592\le m\le0$, the same variance inequality gives
$$
 \langle x,(W_C+mI)x\rangle
 \ge(1+cm)\langle x,W_Cx\rangle+m\|Q_1x\|^2 .
$$
Completing the remaining square gives the universal floor $S_C\succeq 3mI/(1+m)\succeq-3I/2591$. Let $P_{\rm bad}$ project onto all intermediate components in bad cells. Then
$$
 \mathbb E[\operatorname{Re}L_2\mid U]
 \succeq tI-(t+3/2591)P_{\rm bad}.
$$
Under a positive fine-field law, $\|\mathbb E P_{\rm bad}\|=\max_C\Pr(C\text{ is bad})$. Consequently the twice-averaged Hermitian part strictly exceeds $I/64$ whenever this maximum is less than
$$
 \frac{t-1/64}{t+3/2591}=\frac{2591}{536927}.
$$
For every fixed $K>0$, the one-face bound on the fixed predictor patch makes that maximum tend to zero at $\beta=4\log N/K$. [Local absolute-law and signed source bounds](projective_gap_probability_review.md)

**Physical patch probability.** For $j$ distinct faces of the fixed patch incident to a common axis $\mu$, denote their total Wilson price by $E_\mu$. At $s=\beta-1$ the temporal transfer comparison costs $\beta^{3j/2}$. The integrand is bounded by $e^{2j\beta}$, so the rotated signed-to-absolute seam comparison costs $C_j e^{2j\beta-c(\log N)^2}$. Fix $j$ before the period limit. For any $a>0$, Markov's inequality for $E_\mu>K+a$ and the union over axes and translates give the bound $C_{j,K,a}(1+\beta)^{3j_{\max}/2}N^{-4a/K}$. The all-period angular margin is $4803/10000-12/25=3/10000$, so both original running sampling masses are covered for all sufficiently large compatible cubic periods. These sampling masses and the test mass above enter different operators. Source integrals in signed units additionally use the exceptional-event comass bound. [Temporal transfer](../signed_window/temporal_plaquette_transfer.md) · [Sampling windows](projective_gap_probability_review.md)

Around a face $P$ in directions $1,2$ take the four cubes in the two transverse signed directions. Each gives a five-face filling. Write $q_P=\operatorname{tr}_{\mathbf2}(U_P)/2$. The nonabelian product bound for the fundamental chord and weighted Cauchy–Schwarz give a cost $4+1/2=9/2$ in $E_1+E_2$. The four sets of remaining faces are disjoint. The original face is counted twice, giving
$$
 \left(2+4\cdot\frac{2}{9}\right)(1-q_P)
 \le E_1+E_2\le2(K+a).
$$
At $K=1$, all $q_P\ge(4-9a)/13$ with probability tending to one. Proving a full conditional gap on typical inputs at this prescribed stiffness still requires control of the cell matrix on the larger action-constrained set, or another bound on the exceptional cells.

The [exact replay](check_neumann_gap_patch.py) passed all sixteen reflections of the 633 shortest paths, the four disjoint five-face fillings and the four rational Bloch margins.
