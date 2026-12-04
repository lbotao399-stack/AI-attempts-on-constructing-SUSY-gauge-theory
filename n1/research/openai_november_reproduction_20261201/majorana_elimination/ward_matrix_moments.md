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

The [large-period limit](ward_large_period_moments.md) gives both directed distances to two independent matrix measures on the unit interval. At fixed central spin matrices the [centered derivative test](ward_centered_matrix_slopes.md) gives an exact four-matrix criterion and the sharp upper bound on the Ward numerator from the two mixing readings.

At period 36, the four-origin data now give a signed-affine exclusion over the whole mass interval $|m|\le1/2592$. At each such mass **every real weighting of the eight fields with weights summing to one** requires a change of at least $17399/10^{12}$ in one ordered entry to reach the common thermal cone. For symmetric parts the floor is $8778/10^{12}$. The measured fields, origins and seven-node interpolation are those of the [full-cap calibration](ward_centered_matrix_slopes.md#all-masses-in-the-period-36-cap).

For the first floor use the six differences under transposition and the negative-spin electric diagonals at $t-1,t$. For the second use five single-clock current squares and three neighboring-clock squares, as listed in the [replay](check_ward_mass_bank.py). On each mass cell solve the same eight field equations for a linear combination of the eight forms with value $-1$ on each field, in the units of the exact replay. For the eight squares all coefficients must be positive. With center evaluation matrix $C$ and interval radii $R$, the nonnegative matrix $V=|C^{-1}|R$ bounds the relative matrix uncertainty entrywise. The replay verifies $(I-V)^{-1}\ge0$ entrywise. Its product with the vector of ones gives a strictly positive vector $u$ with $Vu=u-\mathbf1$, which proves contraction in the maximum norm weighted by $u$. The componentwise coefficient uncertainty is at most $(I-V)^{-1}V|C^{-1}\mathbf1|$. Normalizing by the sum of the absolute ordered coefficients gives the stated floors, including the continuum of valence masses between nodes.

## Distance of the measured fields

For the [eight period-36 fields](ward_complete_origins.md), vary their probabilities arbitrarily, using the same weights for all entries and their original Wilson-weighted fundamental lifts. Minimize the largest absolute error on the 24 real ordered entries over these probabilities and over all positive finite-node moment models. The distance here is the infimum, including the possibility that a limiting energy diverges.

| Source origins | Entries | Lower bound in units of $10^{-12}$ | Upper bound in the same units | Nodes in upper certificate |
|---|---|---:|---:|---:|
| $0,9,18,27$ | Original ordered | 107986 | 108010 | 8 |
| $0,9,18,27$ | Symmetric part at each clock and spin | 40453 | 40475 | 10 |
| All 36 | Original ordered | 20754 | 20779 | 11 |
| All 36 | Symmetric part at each clock and spin | 4231 | 4258 | 8 |

The symmetric rows allow the two measured real off-diagonal entries to be replaced by their average before comparison. Their discrepancy accounts for part of the first distance. Both lower bounds apply to the actual unrestricted physical readings, which have a common moment measure. The upper bounds use the listed finite moment models.

For the lower bound, contract the measured entries with the [stored integer coefficients](ward_matrix_moment_prices.json). They define a real symmetric matrix polynomial in $q$ by combining the two coefficients on each off-diagonal with their mean. At $q=0$ the electric diagonal and the determinant are strictly positive. Exact positive-axis root counts give zero for both polynomials, so the physical contraction is nonnegative. On each field the upper interval endpoint of the contraction divided by the sum of absolute ordered coefficients is negative, including an allowance of $10^{-17}$ for the fundamental lifts. Convexity gives the displayed lower endpoint for every weighting. For the upper bound use the stored nonnegative field weights and positive rational nodes with positive semidefinite rank-one matrix weights. Rational interval subtraction of each modeled moment from the weighted measured entries bounds all coordinates at once. [Exact replay](check_ward_matrix_moments.py)

## Signed field weights

At the same four origins allow arbitrary real weights of sum one, with unbounded total variation. The distance of all such mixtures to the positive moment cone still satisfies
$$
 43935\le 10^{12}\,\text{distance on the original ordered entries}\le45221,
 \qquad
 15737\le 10^{12}\,\text{distance on their symmetric parts}\le20656.
$$
The lower bound needs a price taking the **same** negative value on every field. Simply widening eight fixed prices would incur an error proportional to the total variation of the weights.

Use the measured row intervals in units of $10^{-12}$, including the lift allowance. Let $A$ be their midpoint matrix (eight rows), $W$ their matrix of radii and $p$ the stored integer price. For the eight selected columns $J$ write $A_J$ for the corresponding square matrix. Given any exact row matrix $X$ in these intervals, change only the price coordinates in $J$ by a vector $z$ to solve
$$
 X_J z=-10^9 c\,\mathbf 1-Xp
$$
with the positive integer $c$ in the certificate. Absolute values in the following bounds are entrywise. Set $K=|A_J^{-1}|W_J$ and $e=|A_J^{-1}|(|-10^9c\,\mathbf 1-Ap|+W|p|)$. The maximum row sum $\eta$ of $K$ is less than one in each replay. Thus $X_J$ is invertible and $|z|\le e+K\mathbf1\|e\|_\infty/(1-\eta)$. Let $b$ be the ceiling of the sum of these last component bounds. The stored price polynomial exceeds $b(1+q^D)I$ for $q\ge0$ by the same diagonal and determinant root counts as above. The repair changes its operator norm by at most $b(1+q^D)$ and costs at most $b$ in the ordered coefficient norm. Therefore every signed weighting of total weight one has the same contraction $-10^9 c$ with a price positive on the physical measure. The discrepancy is at least $10^9c/(\|p\|_1+b)$ in the indicated units. The upper certificates use explicit signed weights and positive finite-node measures; interval errors enter with absolute weights.

## Which physical constraints exclude the four-origin mixtures?

Keep just real symmetry at the six spin and clock pairs and positivity of the negative-spin electric diagonal at $t-1,t$. The distance from the signed mixtures to arrays satisfying these eight tests lies in $[18442,18475]/10^{12}$. Each test is essential within this subsystem.

To compute the distance, take the six ordered differences $EB-BE$ followed by the two electric diagonals. Write their eight field rows, in units of $10^{-12}$, as the square matrix $X$. The [interval replay](check_ward_projected_tests.py) verifies invertibility for every allowed $X$. Solve $Xp=-\mathbf1$. Every component of $p$ is nonzero, and its last two components are positive. The test values $y$ of signed mixtures with total weight one fill exactly the hyperplane $yp=-1$, since their weights are $yX^{-1}$. Omitting test $j$ permits $y_j=-1/p_j$ with every other entry zero.

An ordered-entry error $d$ permits each difference to change by $2d$ and each diagonal by $d$. These eight tests use disjoint raw coordinates, so taking $y_j=-2d\operatorname{sgn}(p_j)$ on the differences and $y_j=-d$ on the diagonals attains the minimum
$$
d=\left(2\sum_{\substack{1\le j\le6\\\text{symmetry tests}}}|p_j|+p_7+p_8\right)^{-1}.
$$
The interval calculation encloses $p$ by the inverse perturbation bound used above.

After symmetrizing each matrix, the signed weights $-1/2,1/2,1$ on chains 3, 5, 6, respectively, give six strictly positive matrices. Their least eigenvalues are all at least $28379/10^{12}$, by the interval determinant divided by the upper trace. Yet every signed mixture violates temporal positivity even if each spin is allowed its own moment measure.

For this last assertion take five single-clock squares, with rows $(\text{lag},\text{spin},u_E,u_B)$,
$$
(0,+,7,-5),\ (1,+,7,-2),\ (0,-,8,5),\ (1,-,0,1),\ (1,-,1,-8).
$$
Add three [two-clock squares](positive_diagonal_ward_sign.md) in the negative spin, with $(u_E,u_B,v_E,v_B)$ equal to $(0,4,1,-5),(0,6,1,-5),(1,-6,-1,3)$. Each integrates a squared real source against a positive matrix measure for that spin. Take these eight forms as the columns of $X$. Now all eight prices solving $Xp=-\mathbf1$ are positive, throughout the measured intervals. The reciprocal of the sum of the prices weighted by the absolute ordered-coefficient norms is at least $10143$ in the same units. It bounds from below the necessary largest ordered-entry change, even after symmetrization. The [exact replay](check_ward_projected_tests.py) includes the lift errors before taking the matrix inverse.

## Complete period-36 signed mixtures

The [additional Slurm receipts](ward_thermal_planes_full36.json.xz) supply the remaining 32 source times on each of the eight fields. Three seven-core jobs returned seven complete origins each before timing out. Jobs 6133084, 6133085 and 6133086 supplied the missing origins 33, 34 and 35 on chain 0. The [replay](check_ward_thermal_planes.py) checks all 288 field–origin pairs against the previous direct solves and their field hashes, and reconstructs all six direct readings from the ordered entries.

| All 36 origins, arbitrary signed field weights of sum one | Lower bound in units of $10^{-12}$ | Upper bound in those units | Model nodes |
|---|---:|---:|---:|
| Original ordered entries | 4970 | 5168 | 10 |
| Symmetric part at each clock and spin | 2031 | 2102 | 9 |

The [six-coordinate period-36 calibration](ward_thermal_weight_floor.md) admits a zero with positive denominator. Even at that mixture the 24 ordered readings cannot come from a common physical measure. On the symmetric parts alone, chains 5, 6, 7 with weights $1,1,-1$ give six positive matrices with least eigenvalue at least $1137/10^{12}$. Eight single-spin squares still require an entry change of at least $1370/10^{12}$ for every signed mixture. [Reduced tests](check_ward_projected_tests.py)

For the full lower certificates let $F$ have the eight test forms as columns in ordered-entry coordinates. In the ordered calculation they are the six symmetry differences and the negative-spin electric diagonals at $t,t+1$. For the symmetric data they are eight nonnegative one- or two-clock squares from the reduced tests. Retain $A,W,X,p$ from the four-origin calculation. With the positive target integer $c$ stored for this certificate, set
$$
 z=(AF)^{-1}(-c\mathbf1-Ap),\qquad K=|(AF)^{-1}|W|F|.
$$
For each true $X$ in the measured intervals the exact corrected price is $p+F(z+v)$ with $X[p+F(z+v)]=-c\mathbf1$. The replay verifies $\|K\|_\infty<1$, so $XF$ is invertible. Taking absolute values in the correction equation gives
$$
 |v|\le (I-K)^{-1}|(AF)^{-1}|W|p+Fz|.
$$
Write $e$ for this componentwise upper bound. A symmetry difference vanishes on each physical atom. For every nonnegative test, replace its coefficient $z_j+v_j$ by the integer $\lfloor z_j-e_j\rfloor$. The resulting price polynomial is positive on the entire half-line by exact diagonal and determinant root counts. Adding the omitted nonnegative forms preserves positivity. The absolute ordered-coefficient sum is at most $\|p+Fz\|_1+\||F|e\|_1$. Dividing $c$ by this bound proves the lower endpoints; the finite-node upper models use signed interval arithmetic. [Certificates](ward_matrix_moment_prices.json) · [Exact replay](check_ward_matrix_moments.py)

Li Botao, human operator. OpenAI Codex calculation. Internal OpenAI Codex reviewer transfer_review separately checked the compression proof, its endpoint interpretation and the real symmetry condition, and reproduced the signed-weight bounds by rational elimination and Bernstein subdivision.
