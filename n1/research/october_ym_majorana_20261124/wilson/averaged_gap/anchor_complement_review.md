# Independent AI scope review of the pointwise anchor-complement gap

Human operator Li Botao. Reviewer OpenAI Codex, independently assigned from the theorem and certificate author. Wilson–Majorana route, B08, 26 November 2026. Inputs are [PR167][pr] at `4554ba9c48940114ffe0a37a03b298b3ee4cf39b` and the supplied `certify_anchor_complement.py`. This is an analytic AI review with exact integer verification.

**Verdict.** On every admissible two-step centered ratio-three torus and every pair of compact fine and intermediate gauge configurations, let $P$ retain the intermediate sites outside the embedded final centers. On $\operatorname{ran} P$ the compression $P L_2 P$ satisfies
$$
\operatorname{Re}(PL_2P)>\frac1{4608}I
\qquad (|m|\le1/2592).
$$
All four spinors and three adjoint colors at each retained site are present. The estimate is pointwise in the links and independent of the torus size.

**Three-cell estimate.** In one fine three-cell $C$ sample its 81 sites uniformly and, for a given site with $k$ nonzero offset components, its $k!$ shortest paths uniformly. The transported spinor has variance $(\|x_C\|^2-\|(Q_1x)_C\|^2)/81$. Test the variance against the spinor at the root and telescope along each path, with a zero increment at depths beyond that path. For an edge at the $d$th depth, the sum over endpoints of its path probabilities is
$$
\sum_{\substack{0\le j\le4-d\\\mathrm{remaining\ path\ directions}}}
\binom{4-d}{j}2^j\frac{(d-1)!j!}{(d+j)!}.
$$
The $d-1$ prefix directions may be permuted arbitrarily, the specified edge is next, and the remaining $j$ directions may be permuted arbitrarily. In increasing depth these coefficients are $10,3/2,1/2,1/4$. Applying Minkowski in the site-and-path Hilbert space to the four distinct depth increments, then Cauchy–Schwarz over the four depths, bounds the squared loss by $49/4$ times the sum of the **distinct** internal squared covariant differences. Thus with $W_C$ one half of that edge sum,
$$
\|x_C\|^2-\|(Q_1x)_C\|^2\le (49/2)W_C .
$$
Transport is unitary also on a thermal seam. No local gauge choice or flatness constraint enters this bound.

**Nine-cell comparison.** Let $A$ consist of the fine three-cells whose intermediate roots are embedded final centers, and assume $y$ vanishes at these roots. Let $W$ be the full fine Wilson half-gradient energy and $B=\|Q_1x-\sqrt3y\|$. Since $B^2\ge\|(Q_1x)|_{A}\|^2$, with $|_A$ here retaining the anchor cell outputs,
$$
W+B^2\ge W-(49/50) W_A + \|x_A\|^2/25 .
$$
Group the bonds before applying the scalar inequality $|\|x_i\|-\|x_j\||\le \|x_i-T_{ij}x_j\|$, where $T_{ij}$ includes its seam sign. All bond coefficients are positive. Discard the bonds passing between distinct nine-cells. In each box $\{-4,\ldots,4\}^4$, the resulting scalar matrix $H$ has edge weight $1/100$ on any edge entirely in the central $\{-1,0,1\}^4$, weight $1/2$ on all other internal edges, and site potential $1/25$ on that central three-cell. The closure is Neumann, including boxes which cross a periodic cut.

The verifier's 70 positive integers specify a vector $w$ constant on each signed-permutation orbit. In the supplied script, the computed $\mathrm{image}$ is $100(Hw)_i$, so the integer residual checks exactly $(Hw)_i>w_i/2160$. For a finite real weighted graph Laplacian plus real potential, writing a test as $u_i=w_i v_i$ gives
$$
\langle u,Hu\rangle=
\sum_{\substack{ij\\\mathrm{unordered\ internal\ bonds}}}
H^{\rm edge}_{ij}w_iw_j |v_i-v_j|^2
+\sum_{\substack{i\\\mathrm{box\ sites}}}
\frac{(Hw)_i}{w_i}|u_i|^2 .
$$
This proves the strict bound on the whole scalar space, including tests outside the symmetry sector. I ran the supplied script with `python3 -I -B`; its minimum integer residual was $4{,}839{,}420$. I independently recomputed all 70 orbit rows using upward and downward moves of the four ordered absolute coordinates, with multiplicity two from zero and only an inward move from four. The smallest slack $(Hw)_i-w_i/2160$ was $80657/3600$ at $(0,0,0,0)$, giving the same integer. The depth coefficients above were recomputed directly from their factorial formula.

**Mass, Schur and orientation.** Put $G=W+B^2$. The scalar bound gives $\|x\|^2\le2160G$. Hence
$$
m\|x\|^2+G\ge G/6,\qquad
\sqrt3\|y\|\le B+\|Q_1x\|\le(1+\sqrt{2160})\sqrt G<48\sqrt G
$$
for $G>0$, and the zero case has $x=y=0$. In the original joint form the additional term is $\|Q_2y\|^2\ge0$. Evaluate at $x=\sqrt3 L_1^{-1}Q_1^\dagger y$ with $y=Py$. Its first row vanishes and the second gives exactly the tested $L_2$ form. This proves the displayed strict compression bound. Taking a Schur complement of the Hermitian part itself would generally give a different matrix.

Sitewise charge conjugation and the original quaternionic reality commute with $P$. The first lifted matrix $L_1$ has the established lower bound $1/54+m$; the complementary compression meets the second bound above. Each normalized Pfaffian is real and positive: on the straight segment from the identity to its matrix the Hermitian part stays positive, charge skewness and reality persist, and the normalized Pfaffian at the identity is one. Thus, using the original orientation, the ordinary skew-Schur Pfaffian identity eliminates both factors exactly. Block reorderings change numerator and reference Pfaffian by the same orientation sign. The constants and sources from the original Gaussian factors must be retained. Berezin elimination of these blocks transports every source row and produces the corresponding quadratic contraction with their inverses even when the surviving-center matrix is singular. The bounds on the eliminated inverse norms are $1/(1/54+m)$ and $4608$.

The surviving center matrix is the exact Schur complement of $PL_2P$, with $12$ complex coordinates per embedded center. Restriction to centers identifies the full kernel bijectively with its Schur kernel; the complementary components of a zero vector are reconstructed by applying the eliminated inverse to its center couplings. A full null vector need not vanish on the complement. By the Hermitian and singular-value min–max principles there are at most $12$ times the number of centers eigenvalues of $\operatorname{Re}L_2$ or singular values of $L_2$ below $1/4608$. Geometric nullity obeys the same bound. This reasoning supplies neither an algebraic eigenvalue count for a general nonnormal matrix nor a positive gap for the surviving Schur operator.

The same proof gives $\|x\|^2+\|y\|^2<2928G$ on the eliminated *joint* space. Its full compression therefore has Hermitian part at least $1/17568$. It is finite range one in the graph of final nine-cells, with volume-independent norm at most some fixed $M$. If $J$ denotes this joint compression, $\alpha=1/17568$, $t=\alpha/M^2$, and $q=\sqrt{1-\alpha^2/M^2}$, then $\|I-tJ\|\le q<1$. The Neumann series gives the eliminated inverse block bound $tq^{d}/(1-q)$ at nine-cell graph distance $d$. This controls propagation through the eliminated variables only. The interacting Ward root and full signed source normalization remain open.

[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md
