# Connected forces tested by the actual next gauge transition

OpenAI Codex. Let $V$ be the incoming links for one physical side-three gauge transition and $W$ its outgoing links. For each output edge $h$, the actual mean $M_h(V)$ of its $81$ ordered path transports is a vector in the real quaternion unit ball. The quaternion dot product is the real fundamental trace divided by two in the transition exponential. Given $V$, the normalized next gauge kernel $K_\beta(dW\mid V)$ is a product of laws on the unit three-sphere with densities proportional to $\exp(\beta W_h\cdot M_h)$. This kernel applies to bounded gauge tests when the next gluino is integrated. For a measurable outgoing test $|O(W)|\le1$, write

$$
 f(V)=\int O(W)\,K_\beta(dW\mid V).
$$

Fix the other incoming links. Let $X$ be the unit right tangent on one incoming edge, $J$ the maximum number of output path stencils meeting one incoming edge, and $L$ the maximum length of an ordered path in one stencil. Both integers are bounded by the actual fixed stencil independently of period, including repeated edge occurrences on short tori. Product Haar on the one selected incoming edge is denoted by $dV_1$. Then

$$
 \int |X f|\,dV_1\le (16\sqrt3/\pi)JL\sqrt\beta .                 \tag{1}
$$

**Conditional variance and the compact circle integral.** Write $r=|M_h|$. If $r>0$ and $u=M_h/r$, then $y=1-W_h\cdot u$ has density proportional to $e^{-\beta r y}y^{1/2}(2-y)^{1/2}$ on $(0,2)$. Integrating the derivative of $e^{-\beta r y}y^{3/2}(2-y)^{1/2}$ gives

$$
 \beta r\,\mathbb E y=\tfrac32-\tfrac12\mathbb E[y/(2-y)]\le\tfrac32,
 \qquad \mathbb E|W_h-u|^2=2\mathbb E y\le3/(\beta r).
$$

The derivative of the normalized kernel density is its density times $\beta\sum_h (W_h-\mathbb E W_h)\cdot XM_h$, with the sum over affected output edges. By the variance estimate its $L^1(dW)$ norm is at most $\sqrt{3\beta}\sum_h |XM_h|/\sqrt{|M_h|}$ away from zeros. Along a full unit incoming-link rotation, each real component $p(t)$ of $M_h$ is a bounded real trigonometric polynomial of degree at most $L$. A nonconstant such polynomial has at most $2L$ preimages of almost every level. Decomposition into monotone intervals yields

$$
 \int_0^{2\pi}\frac{|p'(t)|}{\sqrt{|p(t)|}}\,dt
   \le 2L\int_{-1}^1\frac{ds}{\sqrt{|s|}}=8L .
$$

Constant components have zero derivative. Almost everywhere, $|M'_h|/\sqrt{|M_h|}$ is bounded by the sum of these four component quotients, with a zero summand for an identically zero component. If $M_h$ vanishes identically along a circle its first derivative is zero throughout. Otherwise its zeros on that circle have measure zero. Average the circle bound using Haar invariance and divide by $2\pi$. This proves (1) even with arbitrary fixed exterior and no restriction on the path means.

**Several edges.** Let $l$ be the number of differentiated incoming links and give them independent Haar measure, with arbitrary fixed exterior. For $\beta\ge1$ define
$$
 b_l(\beta)=
 \begin{cases}
 \beta^{-1/2},&l=1,\\
 \beta^{-1}\log(1+\beta),&l=2,\\
 \beta^{-1},&l\ge3 .
 \end{cases}
$$
Then for any $l$ distinct unit incoming-link tangents,
$$
 \int |X_1\cdots X_l f|\,dV_1\cdots dV_l\le C_l\beta^l b_l(\beta).
                                                                    \tag{2}
$$

To prove this, let $S_i=\beta\sum_h (W_h-\mathbb E W_h)\cdot X_iM_h$ be the first logarithmic derivative of the kernel. For the same conditional sphere law, writing $\lambda=\beta r$, one has $\mathbb E |W_h-\mathbb E W_h|^l\le C_l(1+\lambda)^{-l/2}$. For $\lambda\ge1$, the normalizing $y$ integral on $[0,1/\lambda]$ is bounded below by $c\lambda^{-3/2}$. The $y^{l/2}$-weighted integral on $[0,2]$ is bounded above by $C_l\lambda^{-(3+l)/2}$ by extension of the exponential tail to infinity. Use $|W_h-u|^2=2y$ and Jensen's inequality for the centered moment. When $\lambda\le1$ boundedness suffices, including $r=0$.

Along a marked Haar circle, $|X_i M_h|\le L$. Using the coordinate coarea bound in the proof of (1) for the decreasing weight $(1+\beta |p(t)|)^{-l/2}$ therefore yields

$$
 \int |X_iM_h|^l(1+\beta|M_h|)^{-l/2}\,dV_i
       \le C_l\int_0^1(1+\beta s)^{-l/2}\,ds\le C'_l b_l(\beta).
$$

Consequently the joint Haar and conditional next-law integral of $|S_i|^l$ is at most $C_l\beta^l b_l(\beta)$, uniformly in all unselected links. To differentiate the normalized kernel at any real starting field, give the selected right rotations independent commuting parameters $t_i$ with $t_i^2=0$, so their product coefficient is the mixed derivative. Relative to the real kernel the shifted kernel is $e^Q/\mathbb E e^Q$, with zero constant term in $Q$. Subtract the scalar linear terms $\beta t_i\sum_h\mathbb E W_h\cdot X_iM_h$ from $Q$, which cancels in the quotient. Its coefficient at $t_i$ is then $S_i$. Its coefficient at $\prod_{i\in I}t_i$ for $|I|\ge2$ is bounded by $C_l\beta$, because only a fixed number of differentiated path stencils occur. All first coefficients also obey the crude pointwise bound $C_l\beta$.

Expanding the exponential and reciprocal through degree $l$ expresses the mixed derivative of $f$ as a finite sum of products of conditional expectations, with the marked labels partitioned among the factors from $Q$. Any factor of degree at least two leaves at most $l-1$ factors and costs at most $C_l\beta^{l-1}$ for the term. Otherwise the factors are exactly one $S_i$ per mark. Represent the product of conditional expectations with independent samples of the outgoing links given $V$; a shared sample within any one expectation is retained. Hölder with all $l$ exponents equal to $l$ now bounds their joint absolute integral by $C_l\beta^l b_l(\beta)$ from the individual $l$th moments. This proves (2).

If each selected incoming edge meets a disjoint set of output stencils, differentiating the product kernel gives a product of single-derivative factors on disjoint sets of $W$. For fixed unselected links each factor depends only on its own selected incoming link. The bound in (1) then gives $[(16\sqrt3/\pi)JL\sqrt\beta]^l$. More generally, partition the selected edges by the connected components of their incidence with common outgoing stencils. The same product argument applies to each component: the estimate above also bounds the integrated variation of the derivative kernel itself, by the same finite expansion with the terminal test bounded by one and the absolute value taken before the last integration over $W$.

Apply (4) of the [terminal force theorem](terminal_force_cumulants.md) with $l=k-1\ge1$ and this actual next-step test, leaving the last force edge and every other earlier link fixed. If the last terminal and next transition use the same $\beta$, then
$$
 \left|\int f(V)\,\kappa_V(T_1,\ldots,T_k)\,
                     dV_1\cdots dV_{k-1}\right|
 \le C_k b_{k-1}(\beta).
$$
For disjoint output stencils of the first $k-1$ edges this is at most $[(16\sqrt3/\pi)JL/\sqrt\beta]^{k-1}$. For several disjoint incidence components multiply the corresponding bounds $C_l b_l(\beta)$. By duality in $O$, the same estimates bound the variation norm of the resulting measure on the next outgoing gauge links. On the signed window of the terminal theorem multiply by its uniform ratio $R$. This controls bounded next gauge tests after incoming Haar integration. The fixed-radius pointwise interaction and the full next fermionic-source norm of C15 remain open.
