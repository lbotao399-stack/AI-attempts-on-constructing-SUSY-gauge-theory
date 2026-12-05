# Effective mass of a dilute array of local insertions

Issue #305, C14. Li Botao, operator. OpenAI Codex, derivation. Work at any admitted field with the original massless terminal lift $L=D+tQ_b^*Q_b$. Use the positive site weights $W_j(x)=e^{-2s d_N(x,S_j)}$ from the [localized comparison](localized_pin_comparison.md), on its fixed array of disjoint buffered cells. Include the empty selection in the positive sum in [the gauge integral](localized_pin_source_integral.md) and divide by $(1+\zeta)^M$, where $M$ is the number of available centers. The resulting density is precisely the mean of $T_{b,\lambda W_I}$ over independent selections of each center with probability $p=\zeta/(1+\zeta)$. This averaging takes place at fixed fine links.

For $p$ sufficiently small, uniformly in the volume, this mean is bounded by the same physical terminal Pfaffian with a constant additive mass:
$$
 (1+\zeta)^{-M}\sum_{\substack{I\\{\rm subsets\ of\ the\ array}}}
 \zeta^{|I|}T_{b,\lambda W_I}
 \ \le\ T_{b,m1},\qquad
 m=C\lambda\exp[-c|\log p|^{1/5}].                                 \tag{1}
$$
The bound holds coefficient by coefficient in the physical local mass expansion. On the original logarithmic trajectory the exponent $1/5$ is optimal up to constants for such a coefficientwise bound on the full array. There is a stronger bound for arbitrarily many separated insertions.

### Positive coefficients on the physical Majorana field

At each site split the original spin-color identity into its six rank-two projections, one per chiral spin pair and real color coordinate. These commute with the spin reality and chirality and make the original $C$ times each projection skew. Give each pair a separate nonnegative real additive mass. The physical Pfaffian, including $c_b^{r/2}$, is multiaffine in these masses by skew rank two. It is nonnegative throughout the nonnegative orthant by adding a common positive mass, deforming to the identity through strictly accretive real-structure-preserving matrices, and then taking the common mass to zero. To extract the coefficient of a chosen pair set $J$, set all other masses to zero, set those in $J$ equal to $v$, divide by $v^{|J|}$ and let $v\to\infty$. Thus every coefficient is nonnegative, also when the unpinned vacuum or the lifted Pfaffian vanishes. The terminal contact remains part of the constant matrix throughout. [Orientation](measure_and_chiral.md) · [Rank-two positivity](terminal_normalization_equivalence.md)

Write $B_j$ for the independent Bernoulli selection variables, $V_x=\sum_{j\ {\rm centers}}B_j W_j(x)$, and $x(i)$ for the site of pair $i$. The factor multiplying the coefficient on a nonempty pair set $J$ in the diluted density is exactly
$$
 \lambda^{|J|}\,\mathbb E
       \prod_{i\in J} V_{x(i)} .                                    \tag{2}
$$
If all the site masses equal $m$, the corresponding factor is $m^{|J|}$.

### Dependencies of the site factors

For any $R\ge1$ let $V_{x,R}$ retain only centers with $d_N(x,S_j)\le R$. Uniformly in $x$ and $N$, one has
$$
 0\le V_x\le C,\quad \mathbb E V_{x,R}\le Cp,\quad
 0\le V_x-V_{x,R}\le C e^{-sR}.
$$
Indeed a uniformly bounded number of endpoint sets contain any one site. Summing their tails over four-dimensional distance shells costs at most $C\sum_{l>R\ {\rm shells}}(1+l)^3 e^{-2sl}$. In particular $\|V_{x,R}\|_h\le C p^{1/h}$ for all integer $h\ge1$, by bounding $h-1$ factors in its moment by their supremum.

Suppose each center occurs in at most $h$ of the neighborhoods of the chosen pair labels in $J$. Integrate one Bernoulli coordinate in the product of the nonnegative factors $V_{x(i),R}+C e^{-sR}$. Apply Hölder with exponent $h$ to each factor depending on that coordinate, inserting a unit factor of the remaining reciprocal exponent when needed. Each such factor becomes its partial $L^h$ norm; all other factors leave the integral unchanged. Iteration gives the product of their full $L^h$ norms since the independent product measure makes successive $h$th moments compose. It follows that
$$
 \left(\mathbb E\prod_{i\in J}V_{x(i)}\right)^{1/|J|}
       \le C\big(p^{1/h}+e^{-sR}\big).                              \tag{3}
$$
Counting all six pairs per site gives $h\le C_0(1+R)^4$ as an admissible maximum, with the constant including the fixed template diameter. Take $R=\lceil|\log p|^{1/5}\rceil$ and the integer ceiling of this geometric bound as the common exponent. Each term in (3) is at most $C e^{-c|\log p|^{1/5}}$. Substitution into (2) proves (1).

Now take $R=\lceil|\log p|/s\rceil$. For a set of any cardinality such that each available center has at most four pair labels within that radius, (2) is bounded by $(C\lambda p^{1/4})^{|J|}$. This controls every such coefficient at a mass satisfying
$$
 N C\lambda p^{1/4}\le C(N^4\zeta)^{1/4}\longrightarrow0
$$
on the trajectory in the gauge integral, where $0<\lambda\le1$. All terms of degree at most four satisfy the hypothesis. For terms of higher degree the bound depends on local multiplicity and allows an unbounded total number of separated insertions. Positive gauge integration preserves both coefficient comparisons.

### Sharpness for the unrestricted coefficients

On an array containing a mark, choose distinct pair labels at all fine sites in a ball of radius $R$ about one of its endpoints. Write $q$ for the number of chosen pairs. For $1\ll R<N/4$ one can choose $cR^4\le q\le C R^4$. Whenever that center is selected, every factor in (2) is at least $e^{-2sR}$. Consequently
$$
 \left(\mathbb E\prod_{i\in J} V_{x(i)}\right)^{1/q}
 \ge p^{1/q} e^{-2sR}\ge e^{-C|\log p|^{1/5}},
 \qquad R=\lceil|\log p|^{1/5}\rceil .
$$
The last choice fits the thermal torus for the logarithmic trajectory. These are actual positive coefficients. At identity links $D$ is invertible and $\operatorname{Re}L=D^*D+tP>0$. The compression of $L^{-1}$ to the selected pairs is strictly accretive. With $P_J$ their orthogonal projection, the squared Pfaffian ratio for the real perturbation $vP_J$ is the determinant of $1+v P_J L^{-1}P_J$ on its range. Its leading coefficient is nonzero, so the coefficient of the product of these $q$ masses is strictly positive. Continuity gives positivity on an open set of positive gauge measure. Thus a coefficientwise upper comparison with a homogeneous mass must allow the displayed lower scale. A stronger estimate for the integrated terminal functional could still use the sizes of its distinct coefficients. In particular (1) alone leaves the division by the original $Z_0$ open.

[Independent review](localized_pin_dilution_review.md).

Signed by OpenAI Codex.
