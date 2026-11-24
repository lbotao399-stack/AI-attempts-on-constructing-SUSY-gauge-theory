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

**Several edges.** For $l\ge1$ distinct unit incoming-link tangents and $\beta\ge1$, integrating Haar over the first $l$ edges gives

$$
 \int |X_1\cdots X_l f|\,dV_1\cdots dV_l\le C_l\beta^{l-1/2}.    \tag{2}
$$

Indeed move edges $2,\ldots,l$ by complex right parameters $|z_i|\le c_l/\beta$. Only the union of their at most $(l-1)J$ stencils changes. The finite path products give
$\beta\sum_h |M_h(z)-M_h(0)|\le1/4$ for a fixed sufficiently small $c_l>0$. The ratio of the perturbed unnormalized weight to the initial weight differs from one by at most $e^{1/4}-1<1/2$. The normalized complex density thus has modulus bounded by $2e^{1/4}$ times the real density. The same path bounds give $\sum_h|X_1M_h(z)-X_1M_h(0)|\le C_l/\beta$. In the covariance formula for $X_1 f(z)$ subtract the constant $\sum_h\mathbb E_0W_h\cdot X_1M_h(0)$ from its score before multiplying by $\beta$. The real variance estimate above gives

$$
 |X_1 f(z)|\le C_l\left(1+\sqrt\beta
              \sum_{h\ {\rm meeting\ edge}\ 1}\frac{|X_1M_h(0)|}{\sqrt{|M_h(0)|}}\right).
$$

Cauchy's estimate for the remaining $l-1$ derivatives costs $(\beta/c_l)^{l-1}$. The real circle integral on edge 1 proves (2). If each selected incoming edge meets a disjoint set of output stencils, differentiating the product kernel gives a product of single-derivative factors on disjoint sets of $W$. For fixed unselected links each factor depends only on its own selected incoming link. The bound in (1) consequently gives the stronger right side $[(16\sqrt3/\pi)JL\sqrt\beta]^l$.

Apply (4) of the [terminal force theorem](terminal_force_cumulants.md) with $l=k-1\ge1$ and this actual next-step test, leaving the last force edge and every other earlier link fixed. If the last terminal and next transition use the same $\beta$, the mixed terminal force cumulant tested against $f$ has absolute Haar integral after signed cancellation at most $C_k/\sqrt\beta$. More precisely,

$$
 \left|\int f(V)\,\kappa_V(T_1,\ldots,T_k)\,
                     dV_1\cdots dV_{k-1}\right|
 \le C_k\beta^{-1/2}.
$$

For disjoint output stencils of the first $k-1$ edges this is at most $[(16\sqrt3/\pi)JL/\sqrt\beta]^{k-1}$. By duality in $O$, the same estimates bound the variation norm of the resulting measure on the next outgoing gauge links. On the signed window of the terminal theorem multiply by its uniform ratio $R$. This controls bounded next gauge tests after incoming Haar integration. The fixed-radius pointwise interaction and the full next fermionic-source norm of C15 remain open.
