# One thermal moment measure for all six ordered current matrices

Wilson–Majorana B08.3.3, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). Keep the original signed vacuum and the [electric and magnetic midpoint measure](positive_diagonal_ward_sign.md#a-common-positive-measure-at-both-neighboring-clocks). This uses the [November normalization of the marked reading on its own vacuum](../qcd/MASS_BRIDGE.md).

## Exact matrix completion

Set $n=N-2t$, $t=N/3$. In the electric–magnetic plane $S_0,S_1,S_2$ are the real positive-spin current matrices at $t-1,t,t+1$. In reversed order $S_n,S_{n+1},S_{n+2}$ are the real negative-spin matrices at $t+1,t,t-1$. Each physical matrix is symmetric. A positive semidefinite real matrix measure on the signed transition energies gives these six moments of $q=e^{-E}>0$ with the reweighting of the [neighboring-clock proof](positive_diagonal_ward_sign.md#a-common-positive-measure-at-both-neighboring-clocks).

Here is an exact test for a moment representation of all six matrices. Put $D=n+2$, $k=\lfloor D/2\rfloor$. Seek real symmetric two-by-two matrices $Y_0,\ldots,Y_{2k+1}$ satisfying
$$
 S_j=\sum_{\substack{0\le l\le D-j\\\text{binomial expansion}}}
 (-1)^l\binom{D-j}{l}Y_{j+l},
 \qquad j\in\{0,1,2,n,n+1,n+2\}.
$$
Use the two block matrices $H=(Y_{i+j})$ and $B=(Y_{i+j+1})$ for polynomial degrees $0\le i,j\le k$. The necessary and sufficient remaining conditions are
$$
 0\preceq B\preceq H,\qquad
 \ker B=\ker(H-B)=\ker H.                                                \tag{1}
$$
The zero matrices admit the zero measure. Otherwise the resulting measure needs at most $\operatorname{rank}H$ distinct positive finite nodes. At a specified integer $m\ge2$ the stronger inequalities $2^{-m}H\preceq B\preceq(1-2^{-m})H$ give $1/(2^m-1)\le q\le2^m-1$. The union of these tests over $m$ is (1).

Indeed, set $y=q/(1+q)$ and push forward the measure multiplied by $(1+q)^D$. Its total trace is finite because $(1+q)^D\le2^{D-1}(1+q^D)$. Its $y$ moments are the $Y_j$ and $q^j/(1+q)^D=y^j(1-y)^{D-j}$. The Gram forms with weights $1,y,1-y$ have the same nullspace since $0<y<1$ on the support.

Conversely, quotient the space of two-component polynomials of degree at most $k$ by $\ker H$, using $H$ as its inner product. The form $B$ defines a self-adjoint contraction $T$ on this quotient by $\langle u,Tv\rangle=u^{\mathsf T} Bv$ in coefficient coordinates. Its eigenvalues lie in $(0,1)$ by (1). For $j<k$ and a constant column $v$, $T[y^j v]=[y^{j+1}v]$, because pairing either side with every monomial gives the same Hankel block. The spectral projections of $T$ between constant columns thus give $Y_j$ through $j=2k$; at $j=2k+1$ the missing pairing is $\langle [y^k u],T[y^k v]\rangle=u^{\mathsf T}Y_{2k+1}v$. Undo the positive weight and change of variable at these finitely many eigenvalues. This proves (1), including singular data.

Dropping the kernel equalities gives the closure of the moment cone. The same argument allows the eigenvalues $0,1$. Moving any endpoint atoms inward approximates the six data matrices. Conversely the traces of the compactified measures of any convergent sequence are bounded by the previous inequality, so a weakly convergent subsequence gives a measure on $[0,1]$. An atom at $0$ contributes only to $S_0$, and an atom at $1$ only to $S_D$. Representability tests only this projection of the physical transfer measure.

## Distance of the measured fields

For the [eight period-36 fields](ward_complete_origins.md), vary their probabilities arbitrarily, using the same weights for all entries and their original Wilson-weighted fundamental lifts. Minimize the largest absolute error on the 24 real ordered entries over these probabilities and over all positive finite-node moment models. The distance here is the infimum, including the possibility that a limiting energy diverges.

| Source origins | Entries | Lower bound in units of $10^{-12}$ | Upper bound in the same units | Nodes in upper certificate |
|---|---|---:|---:|---:|
| $0,9,18,27$ | Original ordered | 107986 | 108010 | 8 |
| $0,9,18,27$ | Symmetric part at each clock and spin | 40453 | 40475 | 10 |

The second row allows the two measured real off-diagonal entries to be replaced by their average before comparison. Their discrepancy accounts for part of the first distance. Both lower bounds apply to the actual unrestricted physical readings, which have a common moment measure. The upper bounds use the listed finite moment models.

For the lower bound, contract the measured entries with the [stored integer coefficients](ward_matrix_moment_prices.json). They define a real symmetric matrix polynomial in $q$ by combining the two coefficients on each off-diagonal with their mean. At $q=0$ the electric diagonal and the determinant are strictly positive. Exact positive-axis root counts give zero for both polynomials, so the physical contraction is nonnegative. On each field the upper interval endpoint of the contraction divided by the sum of absolute ordered coefficients is negative, including an allowance of $10^{-17}$ for the fundamental lifts. Convexity gives the displayed lower endpoint for every weighting. For the upper bound use the stored nonnegative field weights and positive rational nodes with positive semidefinite rank-one matrix weights. Rational interval subtraction of each modeled moment from the weighted measured entries bounds all coordinates at once. [Exact replay](check_ward_matrix_moments.py)

Li Botao, human operator. OpenAI Codex calculation. Internal OpenAI Codex reviewer transfer_review separately checked the compression proof, its endpoint interpretation and the real symmetry condition.
