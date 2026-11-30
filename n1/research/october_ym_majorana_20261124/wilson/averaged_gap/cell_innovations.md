# Exact October bond integration on a nonflat second blocking cell

Issue 112 and Wilson–Majorana B08, Li Botao, calculation by OpenAI Codex. Fix the fine field and the actual site frame tags of one ratio-three cell. For the original shortest-path row $Q_2=T/9$ let $T_v$ be the mean adjoint transport from $v\in\{-1,0,1\}^4$ to its center. The $k!$ paths use each nonzero coordinate of $v$ exactly once, where $k=\sum_{\mu\;\mathrm{axes}}|v_\mu|$. Write $a\prec v$ for deleting one such coordinate, and $R_{av}$ for the actual signed adjoint transport from $v$ to $a$. Conditional on the shared site frames, the predictor tags and noises are independent on distinct bonds. [Original marked law](../../october/OctoberMarkedTagLaw.lean) · [Recovered patch readouts](../../october/OctoberPatchReadouts.lean)

For an outgoing positive bond write its defining quaternion as $uP$, with centered noise $u$ and prediction $P$. With $b=I_3(z)/I_1(z)$, $d=I_5(z)/I_1(z)$ at noise stiffness $z>0$, set $b=d=0$ at Haar stiffness. The central noise acts on a real color matrix $A$ by
$$
 \mathbb E[\operatorname{Ad}(u)^T A\operatorname{Ad}(u)]
 =\tfrac13\operatorname{tr}(A)I
 +\tfrac b2(A-A^T)+d\big[\tfrac12(A+A^T)-\tfrac13\operatorname{tr}(A)I\big].
$$
Indeed the three terms transform in spins zero, one and two. Integrating the character $\sin((2j+1)\theta)/\sin\theta$ against the original class density gives the normalized multiplier $I_{2j+1}(z)/I_1(z)$. Inversion preserves this density. For forward transport conjugate the displayed answer by $\operatorname{Ad}(P)$ on the right and its transpose on the left before summing the original predictor weights. For inverse transport first conjugate $A$ by $\operatorname{Ad}(P)$ on the left, then apply the central average. The thermal sign occurs once in the first moment and squares to one in the second. The actual connector quaternions $Y_x$ have weighted sum $\sum_{x\;\mathrm{offsets}}w_xY_x$. The Wilson bond cost at a unit quaternion is one minus its dot product with that sum. On the strict minimizing branch its unit direction gives $P$ by Cauchy–Schwarz and the source uniqueness hypothesis. On fallback use the original $Y_x,w_x$.

Put $B_{av}=\mathbb E R_{av}$, of norm at most $b$, and $T_0=I$. Resolving the last bond gives
$$
 T_v=\frac1k\sum_{a\prec v}T_a R_{av},\qquad
 D_v=\frac1k\sum_{a\prec v}T_a(R_{av}-B_{av}),\qquad D_0=I .
$$
Conditional on all earlier distance layers, each $D_v$ at the new layer has zero mean and distinct new vertices use disjoint terminal bonds. Thus $\mathbb E[D_v^TD_w]=0$ for $v\ne w$. With the site blocks ordered by distance define $L_{av}=B_{av}/k$ on incoming bonds and zero elsewhere. From $T(I-L)=D$,
$$
 \mathbb E[T^TT]=(I-L)^{-T}\operatorname{diag}_{v}\big(\mathbb E[D_v^TD_v]\big)(I-L)^{-1}.
$$
The diagonal block at $v\ne0$ is
$$
 \frac1{k^2}\sum_{a\prec v}\mathbb E[(R_{av}-B_{av})^T\,\mathbb E[T_a^TT_a]\,(R_{av}-B_{av})].
$$
Both expectations in this formula are conditional on the same shared frames. The [cell evaluator](october_cell_gram.py) uses the corresponding triangular multiplication on all 81 sites. Only the remaining site-tag mean is needed after this computation.

Write $q=1-b^2$. The variance map sends $I$ to $I-B_{av}^TB_{av}\ge qI$ and preserves positive matrix order. At level one $T_a^TT_a=I$. At level two the two shortest paths have disjoint edges, so the norm of the expected cross product is at most $b^4$. At level three the six shortest paths have six distinct middle bonds. Fixing their first and last bonds gives independent centered path contributions of variance at least $qI$ each. Consequently the five lower bounds for the diagonal innovation blocks are, in order,
$$
 1,\quad q,\quad q/2,\quad q(1-b^4)/6,\quad q^2/24 .
$$
In one spin sector, $\det(I-L)=1$ and the multiplicities are $1,8,24,32,16$ sites of three colors. Thus
$$
 \det\mathbb E[Q_2^TQ_2\mid U]\ge
 81^{-243} q^{24}(q/2)^{72}\,[q(1-b^4)/6]^{96}(q^2/24)^{48}.
$$
Concavity of $\log\det$ permits the final site-tag mean at fixed $U$. The block column sums of $\|L_{av}\|$ are at most $b$ and the row sums at most $8b$, so $\|I-L\|\le1+\sqrt8\,b$. Hence on every original fine field,
$$
 \mathbb E[Q_2^TQ_2\mid U]\ge \frac{(1-b^2)^2}{1944(1+\sqrt8\,b)^2} I.
$$
The [level-by-level estimate](cell_innovations_review.md) further gives $\liminf_{z\to\infty} z^2\lambda_{\min}\ge128/[81(43+\sqrt{985})]$ for this Gram. The original mass-dependent Hermitian part also contains $\operatorname{Re}D_1(U)$. Its comparison to the $1/72$ target uses that term. [Projectively flat inputs and neighborhoods](projective_flat.md)
