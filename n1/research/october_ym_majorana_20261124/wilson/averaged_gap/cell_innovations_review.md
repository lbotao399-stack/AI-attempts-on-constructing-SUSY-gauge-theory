# Conditional path covariance on an October ratio-three cell

Independent AI review by OpenAI Codex for Li Botao. Issue 27, Wilson–Majorana second lift, input `5fa9c151c661ca413c816a2f6d820f2992510ed6`. I checked the physical path average against the original October `StepData.likelihood`, `prediction` and `noise`. The following also gives a full-cell lower bound at large outgoing stiffness. [October transition](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean) · [Original shortest paths and spinor normalization](conditional_coarse_gap_review.md)

**Probability and orientation.** Hold the fine field and all shared site-frame tags fixed. The predictor masses multiply over positive bonds. After selecting the predictors, their link noises multiply over the same bonds with normalized probability Haar. Summing the predictor tag on each bond leaves independent matrix-valued transports. At stiffness $z$ the adjoint mean on that bond is $b=I_3(z)/I_1(z)$ times a convex combination of predictor rotations, with $b=0$ at $z=0$. For an inverse edge the mean is the transpose of the corresponding forward mean. The fixed thermal spin seam multiplies both by the same real sign. Thus each inward transport $R_{av}$ from $v$ to its parent $a$ is orthogonal, and its mean $B_{av}$ has norm at most $b$. Shortest paths in the centered cell use each absolute coordinate at most once. Two distinct internal edges are distinct physical link variables, including for the smallest side admitting the cell. [Tag and seam checks](rough_fixed_input.md)

**Innovations.** An offset $v$ with $k$ nonzero coordinates has $k$ parents. Each possible final edge has $(k-1)!$ shortest prefixes, hence the average from $v$ to the root is $T_v=k^{-1}\sum_{a\;\mathrm{parents}}T_aR_{av}$ with root block $I$. Order the interior vertices by increasing $k$. The block row $T$ has these matrices as columns, and its deterministic strictly upper triangular matrix $L$ has blocks $L_{av}=B_{av}/k$. Then
$$
 D=T(I-L),\qquad
 D_v=k^{-1}\sum_{a\;\mathrm{parents}}T_a(R_{av}-B_{av}).
$$
The innovation of every nonroot vertex has zero conditional mean given all edges entering earlier levels. For two vertices in the same level their incoming bonds are disjoint and independent conditional on those levels. This proves $\mathbb E[D_v^{T}D_w]=0$ for $v\ne w$, including one root. For the nonroot diagonal one obtains exactly
$$
 \mathbb E[D_v^{T}D_v]=\frac1{k^2}
 \sum_{a\;\mathrm{parents}}
 \mathbb E\big[(R_{av}-B_{av})^T\mathbb E[T_a^TT_a](R_{av}-B_{av})\big].
$$
Each edge is independent of all its prefixes, and the off-diagonal parent terms vanish by centering the two distinct final edges. Therefore
$$
 \mathbb E[T^TT]=(I-L)^{-T}\operatorname{diag}_v\big(\mathbb E[D_v^TD_v]\big)(I-L)^{-1}.
$$
The determinant of $I-L$ is one. This formula is conditional on the site tags. A uniform lower matrix bound survives integrating those tags; one must keep the tag-conditioned $L$ inside this last average.

I independently enumerated a two-axis square with four directed edges and a signed inverse on the second and fourth. Each edge had independent noise supported on the identity and the three diagonal half-turns with probabilities $(5,1,1,1)/8$, giving adjoint mean $I/2$. For the four predictor rotations I used respectively the cyclic axis permutation, the swap of axes one and two with third-axis sign reversal, and the products of these two respective rotations on the right by $\operatorname{diag}(1,-1,-1)$. Integer summation over all $4^4=256$ configurations gave diagonal innovation blocks $I,3I/4,3I/4,3I/8$ and exactly zero off-diagonal blocks in the $12$-dimensional congruence. This finite check exercises the transpose, noncommuting products, and endpoint ordering.

**Stronger diagonal floors.** Put $q=1-b^2$. Orthogonality gives $\mathbb E[(R-B)^T(R-B)]=I-B^TB\succeq qI$. At levels zero and one $T_v$ itself is orthogonal. At level two the two shortest paths are edge-disjoint. Their product cross expectation has norm at most $b^4$, by independence and the bound on each of the four edge means. Thus $\mathbb E[T_v^TT_v]\succeq(1-b^4)I/2$ at that level.

At level three fix all first and last edges in the three-dimensional shortest-path subcube. The six permutations use six distinct middle edges. Their prefixes and suffixes are fixed orthogonal matrices. Each path's centered conditional squared norm on a vector is at least $q$ times the vector's squared norm. Conditional covariance of the average therefore contributes at least $6q/6^2=q/6$ in every direction, independently of its conditional mean. Substitution into the preceding final-edge identity gives the following lower bounds $d_k I$ for $\mathbb E[D_v^TD_v]$:
$$
 (d_0,d_1,d_2,d_3,d_4)
 =\left(1,q,\frac q2,\frac{q(1-b^4)}6,\frac{q^2}{24}\right).
$$
The respective site multiplicities are $(1,8,24,32,16)$. For one spin the Gram of the original cell row $Q_2=T/9$ has determinant bounded below by
$$
 \det\mathbb E[Q_2^T Q_2]\ \ge\ 81^{-243}
 d_1^{24}d_2^{72}d_3^{96}d_4^{48}.
$$
The powers include all three adjoint colors at each site. After averaging over the remaining site tags the determinant inequality still holds by concavity of $\log\det$ on the positive definite cone. At $z=0$ the Gram is exactly diagonal with blocks $I/(81 k!)$ at level $k$ since different paths have at least one singly occurring independent Haar edge. All stated lower floors are attained there. [Earlier middle-edge Frobenius calculation](haar_minorization_review.md)

**Smallest eigenvalue.** From layer $k$ to layer $k-1$ the norm of $L$ is at most $b\sqrt{2(5-k)/k}$. Indeed each column has $k$ parents and each parent has $2(5-k)$ children. Apply the scalar row and column sum bound to the nonnegative block norm matrix. Thus $\|L\|\le\sqrt8 b$, and the actual conditional Gram obeys
$$
 \mathbb E[Q_2^TQ_2]\succeq
 \frac{q^2}{1944(1+\sqrt8 b)^2}I.
$$
For the sharper coefficient bound the norm of $(I-L)\operatorname{diag}(d_k^{-1/2}I)$ on layer norms. Its scalar upper bidiagonal majorant has diagonal $1/\sqrt{d_k}$ and superdiagonal $b\sqrt{2(5-k)/k}/\sqrt{d_k}$ in column $k\ge1$. The lower Gram eigenvalue is at least the reciprocal of 81 times the squared norm of this five-dimensional majorant. As $z\to\infty$ multiply this majorant by $q$. Only columns three and four survive. Their squared norms tend to $3(1+4/3)=7$ and $24(1+1/2)=36$, and their inner product tends to $\sqrt{3\cdot24/2}=6$. Using $zq\to8$ from the one-link Bessel asymptotic, this gives uniformly in the fixed input
$$
 \liminf_{z\to\infty} z^2\lambda_{\min}\mathbb E[Q_2^TQ_2]
 \ge\frac{128}{81(43+\sqrt{985})}.
$$
Indeed the larger eigenvalue of the limiting two-column Gram is $(43+\sqrt{(36-7)^2+4\cdot6^2})/2$. The uniform matrix bounds also hold with all four spins by tensoring with their identity.

For the signed negative bare mass $m$ on the N15 cap, the recentering bound adds $3m/(1+m)$ to the full-cell Gram floor to bound the conditional Hermitian part of the second lift. The inverse-square stiffness floor strengthens the earlier inverse-cubic bound on the full Gram. The existing estimate using only the center and first shell together with the kinetic energy already reaches an inverse-linear mass width. This calculation integrates one unweighted outgoing October gauge transition at the fixed fine field. A later fixed field, Pfaffian-weighted histories, and the two original signed B08 Ward products require their corresponding conditional measures. [Prior full Gram and kinetic estimates](haar_minorization_review.md)
