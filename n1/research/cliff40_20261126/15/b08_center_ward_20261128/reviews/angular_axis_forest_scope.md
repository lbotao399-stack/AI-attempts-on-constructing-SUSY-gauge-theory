# The weighted forest at the two running Ward masses

Issue 149, Wilson–Majorana B08.3, human operator Li Botao. Independent AI review by OpenAI Codex. Input commit `3c7e35a59e64faa73f15e3a25c6f32e8498aab3f`. Reviewed calculation `cab94d91458852abbb64e6920c5fcd168ac8ed0e` and rational checker `4c6e4dd77458dc8730d1bd0f2c5a1f4a81838025`. [Weighted forest proof](../physical_period/angular_axis_forest.md)

**Choice of axis.** Given a low-mode witness on its high set $S$, of size $s$ in a box of volume $v$, the least of the $p$ nonnegative axial mismatch sums is at most their mean. Giving that axis weight $r$ multiplies the total upper bound by $1+(r-1)/p$. Fix each possible heavy axis separately in the probabilistic estimate. Each run of its open lines starts on a lower face or after an edge crossing out of $S$. Thus the number of runs is $O(v/L+v/\sqrt\beta)$ and its product with $\log\beta$ is $o(v)$. The union over axes costs $\log p$ per box. The same witness need never minimize a fixed, predetermined axis.

For fixed independent sphere directions, condition successively on the other links for each light edge. All other remaining edge factors are measurable at that step. The uniform single-link bound removes each light factor at cost $3/(3+4\lambda)+o(1)$. After these inequalities integrate over independent sphere directions at fixed remaining gauge field. On a heavy edge the leaf integral is exactly
$$
 \frac12\int_{-1}^{1}\exp[-2r\lambda\beta(1-x)]\,dx
 =\frac{1-e^{-4r\lambda\beta}}{4r\lambda\beta}
$$
for every fixed parent direction and rotation. There are $s$ minus the number of runs such integrations. All light edges are mutable in the four-direction application to the original fully integrated law and in the three-direction application with only temporal links prescribed. The stronger numbers require this condition in the stated proof. An arbitrarily frozen forest can contain an extensive number of light spatial bonds at zero cycle rank.

**Entropy.** For each tangent Gaussian bond the quadratic increase in the mismatch is its weighted sum of the two endpoint variances times the scalar $n_x\cdot R_{xy}n_y\le1$, less the weighted cross contraction. Summing at each site gives at most its weighted degree $a=2(r+p-1)$ in the diagonal part. The off-diagonal part is exactly the weighted symmetric adjacency $A$. Its norm is bounded by $a$. With precision $2\lambda\beta((a+\tau)I-A)$, $\tau>0$, the quadratic contribution is bounded by $\tfrac12\operatorname{tr}[(aI-A)((a+\tau)I-A)^{-1}]\le s$. This cancels the $-s$ in the Gaussian entropy. The positive weights are fixed, so the summed fourth-order bond remainders cost $O(v/\beta)$ in the exponent. The heavy-line integrations cancel $s\log(4\lambda\beta)$ and leave $-s\log r+o(v)$.

On the open box, bipartition reverses $A$, even when $S$ is disconnected. The odd traces vanish. Omitting even orders above 32 from the negative trace series gives an upper determinant bound. Each flat returning word in order $2j$ has the same product of scalar edge weights for every origin, so this product multiplies the unweighted tangent and holonomy error for that word. Only finitely many lengths are retained. Dividing all weights by the light weight $w_2$ gives $a=D/w_2$, where $D=2\sum_{i\;\mathrm{axes}}w_i$, and the heavy-line subtraction gives $\log a-\log r=\log(D/w_1)$. These factors reproduce (2) and (3) with the factor $2j$ in the trace denominator. [Tangent entropy](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/correlated_forest_mass.md) · [Finite closed-word estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/flat_plaquette_forest_mass.md)

**Independent arithmetic.** I replayed `python3 -I -B check_angular_axis.py`. Separately, to compute the weighted return counts, start with $R_0=1$ and $R_{2j}=0$ for $j>0$ in zero axes. On adding an axis of weight $w$, the new count in order $2j$ is
$$
 \sum_{\substack{0\le k\le j\\\mathrm{pairs\ on\ added\ axis}}}
 \binom{2j}{2k}\binom{2k}{k} w^{2k} R_{2j-2k}.
$$
The first binomial chooses positions, the second chooses the positive steps. At lengths two, four, and six this gives $(248,158856,146516480)$ in four axes and $(738,1342566,3349932180)$ in three. Iteration through length 32 and exact rational inequalities give the following bounds for the negative of (3):

| Weights | Lower bound | Upper bound |
|---|---:|---:|
| $(7,5,5,5)$ | $2643/10^7$ | $2644/10^7$ |
| $(13,10,10)$ | $4052/10^7$ | $4053/10^7$ |

For each proposed margin $q$ the independent check used $z=[2\lambda u(r+p-1)/p-\sum_{j=1}^{16}R_{2j}/(2jD^{2j})+q]/32$. Both trials have $0<z<1$. The degree-20 Taylor sum for $e^z$ is a lower bound and adding $z^{21}/(21!(1-z/22))$ gives an upper bound. Raising each endpoint to the 32nd power and comparing to $(1+4\lambda/3)^{p-1}w_1/D$ proves both strict inequalities in each row.

**Physical scope.** For $u=4867/10000$, subtracting or adding $12/25$ and multiplying by $-2/3$ gives $-67/15000$ and $-9667/15000$ respectively. Each term of the physical Wronskian and each of the two original signed products contains two independently integrated rows at $t=N/3$ or a centered neighbor. Summation over finitely many such terms preserves the upper rate. The calculation establishes these decay coefficients on odd and even periods and gives $2603/10000$ for the common spatial flag under its stated conditioning. The signs of the physical Ward products still require the electric secants in the original measure. [Odd-period and short-separation review](all_period_angular_ward_scope.md)
