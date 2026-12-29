# Separated odd clusters and individual microscopic sites in the same estimate

Use the fitted massless measure and all fixed data of [Comparison](README.md). We need an estimate **before summing** the local ordinary directions. The estimate after summing those directions in [Columns (1)](../../overlap_breaking_multiple_columns_dec28.md) does not directly permit an independent test at every choice of their sites.

## 1. A joint bound

Keep $t,d$ fixed, $M=m_N=a_0/a$, $y=x_N$, and $M_{t,N}=a_t/a$. Write $T_{I,t}$ for the exterior coefficient vector with original centered coordinates in their indicated order on the complete retained output, as in [Retained §1](../../overlap_joint_schedule_variation_dec26.md). Include the following bounded lists of coordinates in $I$.

* There are $s$ odd groups of bounded size. Every group lies within $C y$ in lattice units of its center, and has a connected cover of $n\le C(1+y/b_N)$ balls of radius $b_N=\lceil(\log y)^2\rceil$. Different groups have positive fixed physical gaps, also from every remaining coordinate.
* Each remaining coordinate has one position $v$ in a list $L$. Positions may coincide. Select any sublist $L_0$. For $i\in L_0$ put $d_i=\min(M_{t,N},1+\min_{j\ne i}d(v_i,v_j))$ using **all** other positions of $L$, and also the group centers in the inner minimum. Distances are periodic in the maximum norm. With no other point take the cap.

For each $\epsilon>0$,
$$
 \frac1{\mathcal Z}\int\|T_{I,t}\|\,d\mu
    \le C_\epsilon M^{-3s/2+\epsilon}\prod_{i\in L_0}d_i^{-3/2}.       \tag{1}
$$
This bound uses the actual history through $t$. A fixed number $j$ of prescribed output multiplications outside $I$ gives the additional factor $M^{-5j/2}$ inside the same loss by Retained (7). This use of (7) occurs **after** the adjoints have been moved to the output. It gives no such gain on a contraction with a microscopic letter.

## 2. Proof with fixed numbers of labels

Use the two complementary positive readings and the color enlargement in [Block §§1–2](../../overlap_reconstruction_tied_dec27.md) and [Cuts §2](../../overlap_breaking_multiple_cuts_dec28.md). This includes every output line in each factor. A repeated coordinate giving a zero on the original list can be omitted from consideration. Each coordinate contributes a complete pair to exactly one reading. In each reading use one square-zero variable per nonempty group of assigned pairs, and one per assigned individual position in $L$. Thus the input at a group is a **single** even singlet of charge twice its assigned pair count modulo four. A single position has charge two. The group has charge two in exactly one of the complementary factors, irrespective of its total odd size. Keep both factors on the same spacings. Give every charged group the length $D_i=c M$ for a sufficiently small fixed $c>0$ chosen using all gaps and $t,d$. Give every assigned $i\in L_0$ length $D_i=d_i$. Write $D_i=1$ for all other labels. The centers of two distinct labels are separated by at least $D_i-1$ from the viewpoint of label $i$.

We show that the positive reading costs at most
$$
                        C_\delta M^\delta\prod_i D_i^{-3}          \tag{2}
$$
for any $\delta>0$. We detail the loss since a fixed small loss per coordinate in the distance exponent would restrict the number of summed sites. We use the interval estimate of [Paired §3](../../overlap_microscopic_marks_paired_dec26.md), as in [Coincident §2](../../overlap_coincident_marks_variation_dec26.md), with all variables fixed at their positions. Here are the estimates in that calculation.

1. Insert all groups and individual positions at the same level $N$. At the first push use Cuts (2) with the simultaneous-block proof there. The factors $h_N$, scale polynomials and fixed-degree costs, including those for singletons, cost $C_\eta M^\eta$ in total for every $\eta>0$ by [Step (3)–(4)](../../overlap_schedule_step_dec26.md). The extra cost $\exp(C_0\sum n)$ has the same property since $y=O(\log M)$ and $b_N\to\infty$. Use the first-push estimate with one spare unit of output cover exponent, including when a number is taken out. There is no initial connected cover charged on the union of distinct inputs. This calculation excludes no bad configurations.
2. After the first push use the **sum** of the marked norm over anchors. In a single linear step from level $u$ to $u-1$, the even nonconstant estimate of [Local §2](../../overlap_joint_schedule_local_dec26.md) and Retained §2, including the extracted scalar of this step, is $C_{J_u}L_u^{-3}$, $L_u=a_{u-1}/a_u$. There is no child count. Use the finite pre-ratio list of Paired §3 for this linear bound, $\log C_j/\log L(j)\to0$ on the common schedule. This requirement, including the spare output reserve, is used here explicitly. With it the product on any interval from $v$ down to $w$ is at most
$$
                         C_\eta M^\eta (a_w/a_v)^{-3}.             \tag{3}
$$
Indeed beyond a fixed index the extra factor is at most $L_u^\eta$ at every step, and earlier finite levels give a fixed product. No ratio depends on the particular list of positions or on $\eta$. The finitely many steps below any required fixed onset can instead be absorbed at fixed $t$.
3. A nonlinear joining costs $C_\eta M^\eta$ times the product of the input sums. Root at one incoming marked part, bound every other marked hit by its total sum and use the fixed-degree expansion of [Products (7)](../../overlap_schedule_products_dec26.md) with [Marks §3](../../overlap_order_marks_dec26.md). The nonlinear bound is a one-step scale polynomial with fixed powers in this use. The ordinary input exponent two suffices for the larger reserve at this output. It is used just at the joining. Hard predicates stay in their restoring groups. A scalar taken out is recorded at that step with its support and stays outside future connected entries.
4. A coefficient of $k$ nonempty labels contains at most $k-1$ joins, at most $2k-1$ maximal linear intervals and at most $k$ extracted marked factors. This follows by following the disjoint variable sets in the connected recursion down to the output or to extraction. A final product or packing may have several connected trees. Their absolute restored sum at $t$ costs a constant times the products of the corresponding final sums by Retained §4 and Paired §4, with the unmarked vacuum in [Common (3)](../../overlap_schedule_common_dec26.md). The sum over times of scalar extractions and joins costs at most a fixed power of $1+\log M$ because every ratio is at least three. The use of these tree bounds for fixed coefficients avoids a uniform-in-degree convergence assumption.

For a label with $D_i>1$ follow its solitary linear interval to its **first** joining step, say ending at $w$. There is no standalone extraction on this interval by its charge, as in [Odd §1](../../overlap_equation_odd_dec27.md). With $H_w=a_w/a$, (3) supplies $H_w^{-3}$ up to the two missing steps (the first and the joining step). Each missing ratio costs only a power of $L_N$, allowed by Step (3). This conclusion also holds if the first push is the join. If there is no join, use $H_t^{-3}$ and $D_i\le H_t$.

At the first join the output support, even for a scalar, retains the ancestor of this center and of a distinct label, by Marks §§1–3 and Paired §3. Choose the center at an actual slot of its group, or enlarge the cost of the displacement by $2Cy$. In the latter convention a sublist may include only the far side of a group. With output cover size $n'$ the periodic geometry gives
$$
                     D_i\le C\big(1+y+(1+n') b_N H_w\big).
$$
Indeed the ancestor displacement in fine units is $O(H_w)$ and the output diameter in its own units is at most $C(1+n')b_w$. The spare exponential in $n'$ at this one joining pays the product of $(D_i/H_w)^3$ over all labels first joining there up to a fixed power of $1+y$. This reasoning is valid for a join with a previously formed cluster. Only those solitary intervals just ended are charged. No linear step is used twice. Dropping the decay on longer, already joined branches now leaves (2) after choosing the finitely many $\eta$ sufficiently small.

Taking the square root of the product of (2) on the two factors and summing the boundedly many assignments gives (1). Constants also absorb the fixed final line evaluation and the enlargement to colors. This proof uses positivity on the complete readings and absolute estimates on their marked expansions. It has no hypothesis of positivity on individual connected terms.

## 3. Site sums

For $l=|L_0|$ let every one of these sites range over the full fine torus. Other locations are kept fixed. Uniformly in those locations,
$$
                  a^{5l/2}\sum_{v_1,\dots,v_l}\prod_i d_i^{-3/2}
                              \le C_{d,t,l,|I|}.                     \tag{4}
$$
Here the product uses $L_0$. In applying (1) we sum only where the physical gaps hold, then enlarge the resulting nonnegative majorant to the whole torus.

To verify (4), bound each inverse power by the sum over its possible witnesses, including the constant cap $M_{t,N}^{-3/2}$. For a fixed assignment draw one arrow per site, going to the chosen other site, fixed witness or cap. For $K(z)=(1+d(z,0))^{-3/2}$, shell counting in four dimensions gives $\sum K\le C M^{5/2}$ and $\sum K^2\le C M$. Remove any site of indegree zero using the first sum, or the same bound for the cap. The remainder is a disjoint union of cycles of lengths $b\ge2$. The sum on a cycle equals the volume times the convolution power $K^{*b}(0)$. The first two convolutions cost at most $\sum K^2$ by Cauchy–Schwarz and each additional one costs $\sum K$. The power is $4+1+5(b-2)/2=5b/2$, also for a pair of mutual witnesses. There are only finitely many arrow assignments. This proves (4) with independent bounded weights even at coinciding sites.

For a summed local output multiplication use $a^{3/2}$ per site (or $a^{5/2}$) and $M^{-5/2}$ from Retained (7), which already pays its $O(M^4)$ site sum. The polynomial envelopes in $y$ of the local stencils cost an arbitrarily small total power. The locations in a hit that has become a scalar contraction are counted separately in [the comparison](contacts.md).

Signed by OpenAI Codex GPT-6 under Li Botao, 29 December 2026 UTC.
