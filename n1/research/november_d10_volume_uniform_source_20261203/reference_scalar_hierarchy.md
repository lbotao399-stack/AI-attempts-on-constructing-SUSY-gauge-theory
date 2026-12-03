# An all-fixed-degree scalar source estimate on the massless high-stiffness calendar

Fix the original untwisted Wilson action, one adjoint Majorana field with the temporal AP seam, and zero bare mass. There is a **single sequence** of finite positive Wilson gauge stiffnesses for which the physically scaled scalar connected distributions, after the local subtractions below, obey volume-uniform smooth-test estimates for every fixed source degree. The estimates give a common cutoff-first subsequential hierarchy of scalar moments on $\mathbb R^4$. The stiffnesses can be taken to grow arbitrarily rapidly; this construction gives no critical-mass calibration, all-field interacting hierarchy or bound on a radius of analyticity uniform in degree.

For independent commuting local mass shifts $m_y$, let $Z(\boldsymbol m)$ be the original finite-volume Wilson gauge integral of the full oriented Pfaffian. A degree-$r$ connected coefficient is $\kappa^{(r)}_{N,\beta}(y_1,\ldots,y_r)=\partial_{m_{y_1}}\cdots\partial_{m_{y_r}}\log Z|_{\boldsymbol m=0}$, using distinct marker parameters followed by evaluation at the indicated sites, including repeated sites. For an arbitrary joint test $F$ with compact support in $K^r$, its dimensionful smear is $a^r\sum_{\bf y}\kappa^{(r)}_{N,\beta}({\bf y})F(a{\bf y})$. This convention matches the linear physical scalar mass coupling $\delta m_y=a f(ay)$. The logarithm is taken at the integrated, positive physical vacuum. Only the comparison at a central flat uses an invertible fixed-field matrix.

## Free cycles and the bound on proper subclusters

At a central flat the original adjoint spin-color propagator is the translation-invariant free AP kernel $S_N$ of [the quadratic estimate, (1)](reference_massless_pair.md). A time crossing of the seam contributes its actual minus sign. In a chart lifted to one copy of the torus, the connected coefficient at any $r\ge2$ is
$$
 \kappa_N^{(r)}({\bf y})
 =\frac{(-1)^{r-1}}2\sum_{\gamma}
       \operatorname{Tr}\!\left[
         S_N(y_{\gamma_1}-y_{\gamma_2})\cdots
         S_N(y_{\gamma_r}-y_{\gamma_1})\right],                      \tag{1}
$$
where $\gamma$ runs through the $(r-1)!$ cyclic orders. Closed cycles are independent of the lifts because all seam factors at a moved vertex cancel in pairs. To derive (1), take the degree-$r$ coefficient of $\tfrac12\operatorname{Tr}\log(I+D^{-1}\sum_i u_i\Pi_{y_i})$ at the origin; each cycle has $r$ choices of starting point, canceling the Taylor denominator $r$. This algebraic differentiation remains valid when several $y_i$ coincide. The AP time momentum avoids the massless origin at all three colors of the central backgrounds. Define $\kappa_\infty^{(r)}$ by the same cycle sums with the infinite-lattice Fourier kernel $S_\infty$.

Use a fixed Euclidean chart embedding the support box $K$ inside each sufficiently large physical torus, chosen so the differences of its points are represented without wrapping. Equation (1) of the quadratic note gives
$$
 \|S_\infty(h)\|\le C(1+|h|_\infty)^{-3},\qquad
 \|S_N(h)-S_\infty(h)\|\le CN^{-3}\quad (|h|_\infty\le N/2).
$$
Within the centered half-cell $S_N$ obeys the same decay bound up to a constant. Telescope each cycle into a sum of $r$ image errors by replacing one factor at a time. The removed factor costs $CN^{-3}$. Holding the first site fixed, the $r-1$ remaining edges form a labeled tree. Its oriented increments determine the other $r-1$ sites uniquely, even if some sites coincide; passing to all possible increments only increases the absolute majorant. If $D$ bounds the physical diameter of $K$, each increment sum costs at most $C(1+D/a)$ since $\sum_{|h|_\infty\le L}(1+|h|_\infty)^{-3}\le C(1+L)$ in four dimensions. Multiplying by at most $C_K a^{-4}$ anchor sites and by $a^r$ gives
$$
 \left|a^r\sum_{\bf y}(\kappa_N^{(r)}-\kappa_\infty^{(r)})({\bf y})F(a{\bf y})\right|
 \le C_{K,r,a_0}\,P^{-3}\|F\|_\infty,\qquad P=Na,\quad 0<a\le a_0 . \tag{2}
$$

For the infinite kernel fix one cycle and anchor. Put its maximum edge length in the shell $R\le\max_e(1+|h_e|_\infty)<2R$ with dyadic $R\ge1$. Select an edge attaining that maximum, using a sum over its possible indices for an upper bound. Its propagator costs $C R^{-3}$. The other $r-1$ edges give a tree of increments of length $<2R$, each costing $CR$. Thus the full absolute cycle price on that shell is at most
$$
                         C_r R^{\,r-4}.                              \tag{3}
$$
Only the selected longest edge is charged its long-distance decay; every other edge is summed all the way down to length zero. In particular (3) treats every nested or disjoint partial coincidence of a proper subset of the sites. Equivalently every proper subset of the edges after cutting the longest edge is a forest. The estimate avoids separately evaluating any partial-diagonal product of singular continuum distributions.

## A fixed subtraction on the total diagonal

Use the symmetric part of $F$, which has the same smeared value since the mass derivatives commute. For $r=2,3,4$ define $s=4-r$. Write $u=ay_1$ and $v=(a(y_2-y_1),\ldots,a(y_r-y_1))$. Fix, once per degree, a smooth compact cutoff $\chi_r(v)=1$ on a ball about zero. Write $T_sF(u;v)$ for the ordinary Taylor polynomial through total degree $s$ of $v\mapsto F(u,u+v_2,\ldots,u+v_r)$ at zero. Subtract
$$
 C_a^{(r)}(F)=a^r\sum_{y_1\in\mathbb Z^4}
              \sum_{h_2,\ldots,h_r\in\mathbb Z^4}
 \kappa_\infty^{(r)}(0,h_2,\ldots,h_r)\,
       \chi_r(ah_2,\ldots,ah_r)\, T_s F(ay_1;ah_2,\ldots,ah_r).     \tag{4}
$$
The input to (4) is symmetrized, including the choice of anchor through that symmetrization. Thus the counterterm is a symmetric functional of total-diagonal jets. The formulas are lattice sums with a common Euclidean sampling origin; for a compact test we embed its chart before applying (4). The counterterm uses the same infinite-lattice kernel at every period. For $r\ge5$ take $C_a^{(r)}=0$. At $r=1$ subtract the constant infinite-grid massless reading $b_\infty(0)$ in lattice units. Equivalently one can use the fixed-reference scalar reading with its $O(N_*^{-6})$ error on the calendar of [the one-point comparison](reference_massless.md).

For fixed $r$ and $K$, take periods large enough to contain $K$, the support of the counterterm's relative cutoff, and the differences of these positions in one displacement cell. In (2) only the original test is compared across kernels. All remaining sums use $\kappa_\infty^{(r)}$ with no image approximation to the subtractions.

If $R\le c_r/a$ with $c_r$ sufficiently small, all relative positions $v_i$ lie inside the region where $\chi_r=1$, since a cycle path has at most $r-1$ edges. For $r\le4$ Taylor's theorem bounds $F-\chi_r T_sF$ by $C_r(aR)^{5-r}$ times the sup norm of derivatives of order $5-r$. After site counting, the shell bound is $C_{K,r}a^{r-4}R^{r-4}(aR)^{5-r}=C_{K,r}aR$. The dyadic sum to $c_r/a$ is bounded. For $c_r/a<R\le C_{K,r,\chi}/a$ both $F$ and $\chi_r T_s F$ are bounded by the same test seminorm including lower derivatives. The number of dyadic shells in this last range is bounded independently of $a$, and $(aR)^{r-4}$ is bounded there. No summand survives at larger displacements. Coarse $a$ in a fixed finite interval is absorbed into the constants. For $r\ge5$, (3) gives directly $a^{r-4}\sum_{R\le C_K/a}R^{r-4}\le C_{K,r,a_0}$ with no subtraction. Setting $q_r=\max(5-r,0)$ for $r\ge2$, we have proved
$$
 \left|a^r\sum_{\bf y}\kappa_N^{(r)}({\bf y})F(a{\bf y})-C_a^{(r)}(F)\right|
 \le C_{K,r,\chi,P_*,a_0}\max_{|\alpha|\le q_r}\|\partial^\alpha F\|_\infty . \tag{5}
$$
The proof of (5) involves all joint tests, with no factorization requirement. The local terms in (4) specify how coincident extensions are chosen at the three superficially divergent connected orders. The lower orders are not discarded when forming scalar moments.

## Simultaneous transfer to the original integrated law

At fixed $N,r$ all derivatives of the undivided $w(\boldsymbol m;U)$ in the finitely many site labels are smooth gauge-invariant functions of the original links. At singular original fields they are the actual saturated or vanishing Berezin coefficients. Each connected derivative of $\log Z$ is a finite polynomial in ratios of these integrated derivatives to the common positive $Z(0)$. The fixed-period leading central logarithm and positive central AP vacuum in [the reference comparison](reference_massless.md) therefore give convergence of the *actual normalized cumulant* to (1), for every site tuple, at large stiffness. This is ordinary convergence on a finite regulator. No uniform-in-$N$ rate in stiffness is assumed.

Use $a_k=3^{-k}R_0,\ P_j=6jR_0,\ N_{k,j}=P_j/a_k$, with the same zero bare mass on all tori. At each $k$ take a finite positive $\beta_k\ge k$ large enough to meet the earlier reading bounds and, for all $1\le j,r\le k$, to give per-tuple errors at most $N_{k,j}^{-4r}$ for the connected coefficients at every tuple on that finite torus. Take a running maximum of the required lower thresholds to choose a nondecreasing sequence. A single stiffness is used at every period and for every source at a given cutoff. For fixed $K,r$ at most $C_{K,r}a_k^{-4r}$ terms enter the compact smear. The error after multiplication by $a_k^r$ is at most $C_{K,r} a_k^r P_j^{-4r}\|F\|_\infty$, tending to zero at fixed $j$ and uniformly bounded for $P_j\ge P_*>0$. Hence (5) holds on the original signed law for every fixed $j,r$ on the tails $k\ge\max(j,r)$, with constants independent of the physical volume once the chart embeds.

Apply the same local changes of the logarithmic generating functional through each fixed degree and obtain scalar moments by the ordinary sum over set partitions of the tags. For a partition each product acts in **disjoint test variables**. At finite cutoff the block functionals are finite sums of point evaluations and their derivatives, so one may act on the blocks successively on a joint test. Applying (5) to the first block and to every derivative needed by later blocks bounds the product by a fixed joint smooth-test seminorm of order at most the sum of the block orders. Supports stay inside the product of the compact projections of $K^r$. This argument handles coincident spacetime positions across blocks without multiplying distributions on the same variable. Summing the finite partition list gives the desired moment bound; local changes affect precisely the prescribed contact terms, including those carried by disconnected partitions.

At each degree the estimates give compactness on countable dense smooth tests in exhausting boxes. Extract at fixed physical periods first (the countable family of periods can share one inner subsequence), then extract the physical periods from the resulting continuum functionals. The bounds extend to every test by density, and finite-source permutation and the scalar moment–cumulant relations pass on the same hierarchy. For the latter relation one can first test factorized functions, where the products are ordinary complex numbers, and use the density of finite sums of products of smooth compact tests in the joint smooth-test topology on a slightly larger fixed box, e.g. smooth Fourier expansion on a box with cutoffs. The dependency of the constants on $r$ is unrestricted. This is a complete fixed-degree hierarchy for the stated scalar mass channel, at bare mass zero on the selected high-stiffness family. It is compatible with an effectively free sector and supplies no interacting Ward trajectory, scalar generating-function radius, independent topological-sector normalization or all-observable D10 estimate.
