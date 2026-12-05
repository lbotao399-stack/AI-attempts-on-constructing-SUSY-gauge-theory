# The terminal source with the outgoing vacuum contribution subtracted

Issue #305, C14. Input main `29ecb7cb6d831372c48e16f5044e3528880ffa21`. Li Botao, operator. OpenAI Codex, phase_review, derivation. Write $D_0=D(U)$ for the original half-normalized overlap at an admitted incoming field on the thermal torus of side $N=32b$. Assume $D_0$ is invertible and its spin-color site matrices satisfy $\|D_0^{-1}(x,y)\|\le C(1+d_N(x,y))^{-3}$, with $d_N$ the lattice graph distance. The [thermal Green proof](microscopic_thermal_green_review.md) supplies a family with this property. Let $D'=D(U')$ arise from changing links in a fixed number $k$ of microscopic sets of uniformly bounded size and diameter. Both endpoints must have the supported Wilson gap. Constants below may depend on these bounds, $k$, the incoming decay constant, and the fixed terminal rank $r=12\cdot32^4$.

Let $p_0=\operatorname{Pf}(CD_0)>0$, $p'=\operatorname{Pf}(CD')\ge0$ in the physical orientation. For the outgoing averaging map $Q'=Q_b(U')$ put $P'=Q'^*Q'$, $t=1/(bc_b)$ and $c_b=(1-b^{-1})/2$. Uniformly on these field pairs,
$$
 \left|\frac{T_b(U')}{p_0}
 -\frac{p'}{p_0}\,
       c_b^{r/2}\frac{\operatorname{Pf}(C[D_0+tP'])}{p_0}\right|
 \le C_k N^{-3}.                                                     \tag{1}
$$
When $P'=Q_b(U)^*Q_b(U)$ the second factor is exactly the incoming $T_b(U)/p_0$, with the original blocking contacts. The [fixed-block-data changes](blocked_sparse_source_exclusion.md) retain the averaging matrix itself. More generally if $d=\dim\ker D'>0$, then
$$
 0\le\frac{T_b(U')}{p_0}\le C_k N^{-3d/2}.                          \tag{2}
$$
The constants for (2) can be chosen independent of $d$ under the stated fixed-support assumptions.

### Marked local and terminal rows

Let $S$ be the union of all changed bond endpoints. The [two-contour-resolvent calculation](microscopic_thermal_green_review.md) gives constants $c,C_k>0$ such that
$$
 \|(D'-D_0)(x,y)\|\le C_k\exp[-c(d_N(x,S)+d_N(y,S))].
$$
Use the positive diagonal site multiplier $J(x)=\exp[-c d_N(x,S)/2]$ and write $L=J^{-1}(D'-D_0)J^{-1}$. Both $\sum_x J(x)$ and $\|L\|_1$ are bounded by $C_k$: the site dimension is twelve, each matrix block of $L$ is bounded by $C_k J(x)J(y)$, and the number of sites in a distance shell is bounded above by $C_k(1+l)^3$ at radius $l$. Here $\|\cdot\|_1$ is the matrix trace norm.

Schur's row and column sum bound for the incoming Green kernel gives $\|D_0^{-1}\|\le C N$. Each of the disjoint terminal blocks uses a single orthogonal transporter per site with coefficient $b^{-2}$, and includes the prescribed thermal signs. Thus every block of $Q'D_0^{-1}$ in a fixed input site column has norm at most $Cb^{-2}\sum_{l=0}^{2N}(1+l)^3(1+l)^{-3}\le C/N$. The same bound holds for the blocks of $D_0^{-1}Q'^*$. The summability of $J$ and the fixed terminal dimension consequently give
$$
 \|J D_0^{-1}J\|\le C_k,\qquad
 \|Q'D_0^{-1}J\|_1+\|JD_0^{-1}Q'^*\|_1\le C_k/N,\qquad
 t\|Q'D_0^{-1}Q'^*\|_1\le C_r .
$$
For the first bound sum the norms of the site blocks against $J(x)J(y)$. The last uses the rank $r$ and $Q'Q'^*=1$. [The physical rows and their paths](uv20_exact_blocking.md)

### Two Gaussian copies with a variable cross covariance

In the [positive-exponent convention](measure_and_chiral.md), normalized Wick contraction at the incoming field is $K_0=-(CD_0)^{-1}$. On two copies of the fine Grassmann generators define a Wick functional with the skew covariance whose two diagonal blocks are $K_0$ and whose two off-diagonal blocks are $zK_0$ for $z\in\mathbb C$. This is defined also for singular covariance by the Pfaffian contractions of monomials, and takes the value one on the constant. For fields $\chi_1,\chi_2$ on these copies let $F(z)$ be its value on
$$
 \exp[\chi_1^T C(D'-D_0)\chi_1/2]\,
 \exp[t\chi_2^T CP'\chi_2/2].
$$
The first skew matrix is the difference of two physical Majorana matrices. The second is skew since the real spin-diagonal $Q'$ intertwines the original $C$ on its two lattices. Both exponentials terminate in the finite Grassmann algebra. Thus $F$ is an entire polynomial, and changing the sign of copy two proves $F(-z)=F(z)$. At zero, Wick contractions are independent between copies. At one, Wick contractions of every monomial are precisely those obtained by replacing both copies by one incoming field in its given order. The two even exponentials then combine. Therefore the Pfaffians have the actual physical orientations
$$
 F(0)=\frac{p'}{p_0}\frac{\operatorname{Pf}(C[D_0+tP'])}{p_0},
 \qquad
 F(1)=\frac{\operatorname{Pf}(C[D'+tP'])}{p_0}.
$$

For a skew covariance $K$ and skew insertion $A$, the square of the normalized Wick exponential is $\det(1-K A)$. For invertible $K$ this follows by squaring the ratio of the Pfaffians of $-K^{-1}+A$ and $-K^{-1}$. Polynomial continuation gives it for singular $K$ as well. Apply this formula to the displayed insertions. The adjacent factors $C^{-1}C$ cancel because $K_0=-D_0^{-1}C^{-1}$. Factor the localized change as $JLJ$, the terminal insertion as $(\sqrt{t}Q')^*(\sqrt{t}Q')$, and cyclically exchange the rectangular factors by $\det(1+AB)=\det(1+BA)$. This gives
$$
 F(z)^2=\det\left[1+
 \begin{pmatrix}
 JD_0^{-1}JL & z\sqrt t\,JD_0^{-1}Q'^*\\
 z\sqrt t\,Q'D_0^{-1}J L & tQ'D_0^{-1}Q'^*
 \end{pmatrix}\right].
$$
The sum of the diagonal trace norms is bounded by $C_k$. The sum of the off-diagonal trace norms is bounded by $C_k |z|N^{-3/2}$. Since $|\det(1+X)|\le\exp(\|X\|_1)$, the modulus of the original polynomial is at most $C_k$ on the circle $|z|=N^{3/2}$. Cauchy's coefficient bound and evenness give $|F(1)-F(0)|\le C_k/(N^3-1)$. Multiplying by the fixed physical contact factor $c_b^{r/2}$ proves (1).

For (2), represent the second copy by $z\chi_1+\eta$, where $\eta$ is independent of $\chi_1$ in Wick contractions and has covariance $(1-z^2)K_0$. The resulting joint covariance agrees on all blocks for every complex $z$. In each monomial of the terminal insertion, each selected $\chi_1$ generator brings one factor of $z$. Integrate copy one first, including its defect exponential. Its resulting unnormalized Gaussian matrix is $CD'$, with the original $p_0$ in the denominator. An insertion with fewer than $d$ generators has zero integral: in a basis exposing the $d$-dimensional radical, all its generators must be saturated. The remaining $\eta$ contractions are polynomials in $1-z^2$. Thus $z^d$ divides $F(z)$. The maximum modulus principle on the same circle applied to $F(z)/z^d$ gives (2), including $F\equiv0$ when the terminal insertion cannot saturate the radical.

### Each ordered terminal word with its physical contacts

Let $I_{J_0}(U)$ denote the raw coefficient of an ordered terminal word with row list $J_0$, in the [original blocking convention](terminal_normalization_equivalence.md). Use $I_{J_0}(D_0,Q')$ for the same coefficient evaluated with the incoming fine Gaussian and the outgoing physical averaging map. For any fixed bounded ordered terminal rows, both estimates extend:
$$
 \left|\frac{I_{J_0}(U')}{p_0}-
       \frac{p'}{p_0}\frac{I_{J_0}(D_0,Q')}{p_0}\right|\le C_{k,r} N^{-3},
 \qquad
 \left|\frac{I_{J_0}(U')}{p_0}\right|\le C_{k,r}N^{-3d/2}
 \quad(d>0).                                                        \tag{3}
$$
Constants also include the stated row bounds. If the map and external rows are retained, the second coefficient in the first expression is exactly the incoming physical one. When the number of mean generators is less than $d$ its outgoing coefficient vanishes.

Indeed integrate the independent terminal blocking noise with covariance $-c_b C_{\rm term}^{-1}$, where $C_{\rm term}$ is the same spin matrix on the terminal lattice. This gives the finite signed sum of its Wick contractions times words in the physical mean $b^{-1/2}Q'\chi_2$. The lengths of the uncontracted words that survive are even, and all other terms vanish by fine parity. For a surviving ordered list pair its successive terminal rows $u_j,v_j$ and take the coefficient of $\theta_1\cdots\theta_l$ in
$$
 \exp\!\left[b^{-1}\sum_{\substack{1\le j\le l\\\mathrm{row\ pairs}}}
   \theta_j (u_j Q'\chi_2)(v_j Q'\chi_2)\right].
$$
The even pair factors commute so this coefficient is exactly the word in its specified order, with no factorial. The terminal skew matrix of the insertion is $S(\theta)=\sum_j\theta_j(u_j^T v_j-v_j^T u_j)$; its norm is bounded at $|\theta_j|\le1$. The paired-generator formula places $Q'^T S(\theta) Q'/b$ in the copy-two skew exponent. The same determinant calculation now has $\sqrt{t}$ replaced by $1/\sqrt b$ and the matrix $C_{\rm term}^{-1}S(\theta)$ multiplying the rightmost terminal column of blocks in the compression. This follows from $C^{-1}Q'^T=Q'^T C_{\rm term}^{-1}$. Each trace bound holds uniformly on the polydisc. Extract the stated coefficient by Cauchy's formula on the unit circles and then perform the finite signed noise sum. Evenness in $z$, and divisibility by $z^d$ on the outgoing radical, survive both operations. The same proof covers any fixed finite linear combination by linearity. A common bounded spectator can multiply both sides; to identify its value with the incoming spectator, it must be retained by the surgery.

For one fixed Haar-preserving surgery map $U\mapsto U'$ retaining $P'$, suppose the outgoing-to-incoming ratio of the **gauge** plaquette weights is bounded above by $w$ on an incoming set with the declared Green bound. Integrating (1), the absolute error between the outgoing terminal integral and its retained-row vacuum term, divided by the original unrestricted $Z_0$, is at most $C_k w N^{-3}$. The vacuum term here integrates $p' T_b(U)/p_0$ against the outgoing gauge weight in the incoming Haar coordinates. A sum over maps costs the sum of these bounds with the individual weight ratios. For an array with at most $C N^4$ placements, a fixed number of relative microscopic positions per placement, and gauge weight ratio at most $C e^{-a\beta}$, the total absolute connected error in (1) or (3) is at most $C_k N e^{-a\beta}$. This tends to zero if $a\liminf(\beta/\log N)>1$. This estimate sums the absolute errors on the individual mapped sets; it makes no disjointness assumption or assertion about the union counting each field exactly once. The number of changed microscopic supports per map is fixed.

The [exact four-plus-four generator check](check_microscopic_replica.py) tests the ordered endpoints, squared determinant, and radical orders, then generates terminal mean words and restores the blocking-noise signs for a permuted four-row word.

Signed by OpenAI Codex, phase_review.
