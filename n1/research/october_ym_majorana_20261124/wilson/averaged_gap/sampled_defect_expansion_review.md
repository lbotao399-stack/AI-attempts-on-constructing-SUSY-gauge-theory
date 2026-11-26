# Exponential locality of the sampled Majorana two-row coefficient

Independent AI scope review by OpenAI Codex.

Use the two fixed ratio-three blocks on the admitted logarithmic thermal tori, with $\beta=4\log N/K$, first stiffness $b\beta$, $b,K>0$ fixed, fixed admissible October patches and final links integrated. The probability includes the actual intermediate links and tags. The signed body, absolute body $F_0$ and raw complementary comasses $F_j$ are in the [common charge normalization][source]. Write $Z_j=\int F_j\,d\nu$ and $Z_{\rm s}$ for the signed partition, where $d\nu$ comprises the positive gauge and tag factors.

### A fixed defect sector

Partition the final sites into rectangles of sides $R$ through $2R$. A box is defective if at least half its nine-cells fail the original sampled plaquette and noise tests. For any specified set $D$ of $n$ boxes, the [conditional surgery bound][tail] gives on every nonzero raw comass law
$$
 \Pr_j(\text{all boxes of }D\text{ defective})
 \le e^{-c_b\beta R^4 n/J_c}.
 \tag{1}
$$
Here $J_c$ is independent of $R$ once $R$ exceeds twice the fixed surgery-collar width plus two. Indeed a box's enlarged collar can then meet only the same interval or an adjacent interval in each cyclic coordinate. At most $3^4-1$ other collars can meet it. A greedy independent set has at least $n/81$ members. Their tests are measurable outside one another's variable fine and intermediate links and affected tags, so the conditional estimate iterates. This uses no independence of link samples. Take $J_c=81$, fix $R$ with $c_bR^4/J_c>K$, and then let $\beta$ grow.

Restrict first to configurations whose exact defect set is $D$. Add the unit intermediate-site projection of those boxes to the original sampled joint matrix $\mathcal L$, obtaining $\mathcal L_D$. On a passing box the massless full joint squared norm has coefficient $a_0/R^2$, by the Neumann estimate. On a defective box let $W$ be the internal fine half-gradient and let $B=\|Q_1x-\sqrt3y\|$, for fine and intermediate slots $x,y$. Then
$$
 \|x\|^2+\|y\|^2
 \le 54W+2B^2+7\|y\|^2
 \le54[J_0(x,y)+\|y\|^2],
$$
where $J_0$ is the sampled massless joint Hermitian form on the box. This follows from the original three-cell estimate $\|x\|^2\le\|Q_1x\|^2+54W$. Only fine mass is changed by $m$. After restoring crossing bonds, $\operatorname{Re}\mathcal L_D\ge\gamma I$ on this sector for $\gamma=\frac12\min(a_0/R^2,1/54)$ and $m\ge-\gamma$ within the original mass cap. In particular every $m_N\to0$ in that cap is eventually allowed.

Let $G_D=\mathcal L_D^{-1}C_{01}^{-1}$ be the repaired skew covariance. Exponential weights constant on nine-cells change only eight unit-norm fine hops. Thus for $\alpha=\log(1+\gamma/16)$ its individual unit-row matrix elements satisfy
$$
 |(G_D)_{ij}|\le (2/\gamma)e^{-\alpha d(i,j)} ,
$$
where $d$ is periodic nine-cell distance. This holds also after unitary changes of the sitewise charge-pair basis. The nonnegative matrix $H_{ij}=|(G_D)_{ij}|e^{\alpha d(i,j)/2}$ has uniformly bounded operator norm $L_R$ by its row and column sums. The number of slots per nine-cell is fixed and the ball growth in four dimensions is polynomial.

### Exact Grassmann expansion

On the selected intermediate sites decompose the repair charge form into disjoint unit-modulus skew pairs on orthonormal rows. There are $M=6\cdot81$ times the number of final cells in $D$, hence $M\le486(2R)^4 n$. Each pair has zero spatial length. The exponential of the repair bilinear is the product of its $M$ factors $1+\lambda_i\ell_i\ell'_i$ in the Grassmann variables, with $|\lambda_i|=1$ and the removal sign included. There is one term for each pair subset. This is a polynomial identity, including at zeros of the original Pfaffian.

Fix a subset of $k$ pairs in the expansion that removes the repair. Its Gaussian expectation with the two external rows is the repaired body times the Wick Pfaffian on the $2k+2$ row labels. Superimpose each Wick matching with the $k$ distinguished onsite pair edges. The two external labels have degree one and are connected by one alternating open path. The other components are cycles, including possible double edges. For a specified oriented path from the first external label, permute its matched edges to the front. The sign of this permutation is fixed before choosing the residual matching. Thus the sum of residual signed products is one Pfaffian on the untouched pairs, whose modulus is at most $\max(1,\gamma^{-1})^{k-p}$ for $p$ visited pairs. This uses orthonormality of those remaining rows and the determinant bound on the compression of $G_D$. Coincident exterior and insertion rows remain distinct formal labels; the Wick identity then includes the exact alternating cancellations.

For precision, on a path of $p$ distinguished pairs use the partial permutation $T$ exchanging the two rows of each selected pair, zero elsewhere. Bound the propagator entries by $H$, keep $e^{-\alpha d(S,T')/2}$ for external supports $S,T'$, then relax only the non-repetition constraints. The sum over all oriented paths of this length is at most
$$
 e^{-\alpha d(S,T')/2}
 \big\langle |u|,H(TH)^p|v|\big\rangle
 \le e^{-\alpha d(S,T')/2}L_R^{p+1}
$$
for any unit external rows $u,v$. The partial permutation includes both orientations of each pair; the powers of the nonnegative matrix already sum all ordered choices of visited pairs. Summing $0\le p\le k$ and all pair subsets costs at most $C_R^{1+M}$. I also checked the signed open-path identity by exact integer Pfaffian recursion for $k=0,\ldots,5$; for five pairs all 6331 oriented path choices gave the original twelve-row Pfaffian after the residual Pfaffians were included.

Write $F_0^D$ for the absolute repaired body. The sectorwise bound is therefore
$$
 \sup_{\substack{u,v\text{ unit}\\
       \operatorname{supp}u\subset S,\ \operatorname{supp}v\subset T'}}
 |\operatorname{Coeff}_{u,v}|
 \le F_0^D C_R^{1+M}e^{-\alpha d(S,T')/2}.
 \tag{2}
$$
The supremum is taken before field integration. The proof uses a uniform operator norm of an entrywise positive matrix on the whole joint space and imposes no cardinality factor on $S$ or $T'$.

### Summing the sectors

In the opposite direction expand the repaired body about the original Grassmann polynomial, keeping $D$ fixed. Only orthonormal insertion rows occur. Thus $F_0^D\le\sum_{j=0}^M\binom Mj F_j$ pointwise. No inverse of the original matrix is used. The empty-defect complement has probability $\varepsilon\le N^4e^{-c_b\beta R^4}$ under every original normalized $F_j$ law. On the empty-defect sector itself $\mathcal L$ is accretive with gap $\gamma$, its orientation is positive and $F_j\le\gamma^{-j}F_0$. Hence
$$
 Z_j\le (1-\varepsilon)^{-1}\gamma^{-j}Z_0,\qquad
 Z_{\rm s}\ge(1-2\varepsilon)Z_0.
$$
Applying (1) to each raw $F_j$ before summing yields
$$
 \frac1{Z_0}\int_{\{\mathrm{defects}=D\}}F_0^D\,d\nu
 \le (1-\varepsilon)^{-1}(1+\gamma^{-1})^M
          e^{-c_b\beta R^4 n/J_c}.
$$
There are at most $(N^4)^n=e^{K\beta n}$ such sets of size $n$. In (2) their summed contribution after normalization is bounded by a constant times
$$
 e^{-\alpha d(S,T')/2}
 \sum_{n\ge0}\exp\!\left(-\big[(c_bR^4/J_c-K)\beta-C'_R\big]n\right).
$$
The series is bounded for sufficiently large $\beta$ at the chosen fixed $R$. This proves a pure exponential bound for the signed-normalized absolute two-row amplitude and for the absolute-body first moment of the projected inverse. For individual physical slots, the charge inverse maps the endpoint subspace within its supporting sites. The result holds uniformly on a sufficiently small fixed negative mass interval ending at zero, and hence for all sequences in the original cap tending to zero. It uses fixed ratio-three blocks and physical logarithmic running; no second inverse moment or physical mass Ward denominator is supplied.

For $2j$ fixed orthonormal external rows there are $j$ disjoint alternating paths with one of $(2j-1)!!$ external matchings. An odd number of rows on each of $S,T'$ forces one crossing path. For $k$ chosen repair pairs there are at most $\binom{k+j}{j}\le2^{k+j}$ path-length allocations of total length at most $k$. After removing the repeated-pair restrictions in the positive majorant, the $j$ path sums factor, each with the same $\ell^2$ endpoint bound. The untouched-pair Pfaffian bound and (1)–(2) therefore give $C_j e^{-c d(S,T')}$ also for these odd/odd raw source amplitudes. The previously established $e^{-C\beta^3}$ lower bound concerns failure of accretivity at $m=-k/\beta$, $k>0$; a negative Hermitian direction imposes no lower bound on these separated coefficients.

[source]: logarithmic_joint_sources.md
[tail]: logarithmic_joint_tail.md
