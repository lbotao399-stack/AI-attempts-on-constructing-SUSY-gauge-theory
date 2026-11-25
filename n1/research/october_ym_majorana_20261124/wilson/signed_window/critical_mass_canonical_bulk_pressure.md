# The intensive canonical source norm on the full signed Wilson trajectory

On the thermal cubic lattice let $V=N^4$, $\beta=4\log N/K$ with fixed $K>0$, and allow **any** real $m_N\to0$. Use the [canonical norm](critical_mass_canonical_real_edge.md) with weight $h>0$ for each original Majorana coordinate. External source radii can be kept fixed. Then the limit of $V^{-1}\log\|\langle\cdot\rangle_{m_N}\|_h$ exists. It is the same as for the flat thermal massless Wilson operator averaged over independent site gauge rotations. In particular it is independent of the rate of approach to the interacting Ward or pole mass. We give a finite free-box expression with an error bounded by $C_h/L$ at box side $L$. The fixed physical external rows and the signed Ward numerator still require estimates below volume scale.

**The exact dual norm.** For a skew matrix $A$ in the original fixed coordinate basis of $q$ Majorana generators, let
$$
 M_h(A)=\max_{I\subseteq\{1,\ldots,q\}}
       h^{-|I|}|\operatorname{Pf}(A_{I^c,I^c})| .
$$
The Pfaffian of the empty matrix is one and odd orders contribute zero. For $A_m(U)=CD_m(U)$ and normalized pure Wilson law $\mathbb P_{\rm g}$ the complete operator norm equals $(Z_{\rm g}/Z_m)\mathbb E_{\rm g}M_h(A_m(U))$. This follows by duality of the coefficient sum at each field. A single maximizing monomial with its compensating phase suffices, with ties resolved in fixed order. Continuous input coefficients give the same supremum by bounded continuous approximation in the finite Haar measure, or by continuous power weights on the finitely many complementary coefficients. The upper bound with all external tags is the same by the triangle inequality. This uses the stated arbitrary gauge-dependent coefficients and the true signed thermal vacuum.

Direct sums multiply $M_h$. Multiplication of the integrand by the exponential of the change of quadratic action and submultiplicativity of the canonical coefficient norm give
$$
 |\log M_h(A)-\log M_h(B)|
       \le h^2\sum_{i<j\;\mathrm{coordinates}}|A_{ij}-B_{ij}| .       \tag{1}
$$
Indeed the multiplier is a product of $1\pm(A_{ij}-B_{ij})\lambda_i\lambda_j$, each of norm at most $1+h^2|A_{ij}-B_{ij}|$; exchange $A$ and $B$ for the reverse bound. In particular $|\log M_h(A_m(U))|\le C_hV$ at all fields and $|m|\le1$, by comparison with the zero matrix. Changing any one unitary link costs $C_h$ times its adjoint matrix chord, uniformly also after a common site gauge transformation.

**Joint gauge integral.** Use open boxes of $L^4$ sites, retaining the diagonal Wilson term and dropping each hop through their boundaries. Leave the residual strips of width less than $L$ as isolated sites. At fixed $L$ cutting costs $C_h(V/L+LN^3)$ by (1). Inside a box use a tree from one corner with coordinate-ordered paths. At each internal link the rooted chord from identity is bounded by the sum of the chords of a finite list of faces in that box, by interchanging steps in the two ordered paths to its endpoints. Every face appears with multiplicity bounded in terms of $L$. Consequently the sum of these link chords over all boxes is at most $C_L\sqrt{V E}$, where $E$ is the unweighted total fundamental plaquette energy. Removing the diagonal mass costs $C_hV|m|$.

Insert independent Haar site gauges into the numerator using gauge invariance of the pure Wilson law. For fixed original links the tree gauges are fixed; composing them with the Haar site gauges leaves an independent Haar family. Thus the same error bound holds on averaging $M_h$, although the coordinate maximum itself need not be gauge invariant. The product of the averaged zero-mass pure-gauge box factors is independent of the original links. Denote its single-box value by
$$
 B_L(h)=\int M_h\!\left(A_0^{\rm box}(1^g)\right)
                              \prod_{x\;\mathrm{box\ sites}}dg_x .
$$
Here $1^g$ is the gauge transform of the identity links, and the cut has removed all connections between boxes. The pure Wilson probability of $E>V/\sqrt\beta$ is at most $\exp[-\sqrt\beta V+C V\log(2+\beta)]$: in the pure partition lower bound put every link in a radius-$\beta^{-1/2}$ ball about identity, at total action $O(V/\beta)$ and Haar log cost $O(V\log(2+\beta))$. The exceptional integral tends to zero relative to any of the above positive factors because all are between $e^{-C_hV}$ and $e^{C_hV}$. On the complementary event the tree error per site is $C_{h,L}\beta^{-1/4}$. The residual isolated sites contribute $O_h(L/N)$ per site. Hence both the upper and lower limiting logarithms of the numerator divided by $V$ and by its pure partition density (that is, $V^{-1}\log\mathbb E_{\rm g}M_h$) lie within $C_h/L$ of $L^{-4}\log B_L(h)$. Taking $L$ arbitrarily large proves existence of the limit and the asserted box error. The flat orbit on the original torus admits the same cut directly, also across the thermal seam. Finally subtract the [signed thermal vacuum pressure](physical_pfaffian_mass_pressure.md),
$$
 3\int\log D(p)\,\frac{d^4p}{(2\pi)^4},\qquad
 D(p)=W(p)^2+\sum_{\mu\;\mathrm{axes}}\sin^2 p_\mu,\qquad
 W(p)=\sum_{\mu\;\mathrm{axes}}(1-\cos p_\mu),
$$
with all integrals on $[-\pi,\pi]^4$. This proves the normalized claim.

**Two exact ranges and the saturation obstruction.** If $h\le20^{-1/4}$ the limiting normalized logarithm is exactly $-12\log h-3\int\log D(p)\,d^4p/(2\pi)^4$. At mass zero the squared row norm of $A_0$ is $4^2+4$: at each axis the forward and backward spin projectors sum to the identity in the row square, and the neighbors are distinct for $N\ge3$. Charge and link transports are unitary. Hadamard on each principal submatrix $J$ gives $|\operatorname{Pf}(A_{J,J})|\le20^{|J|/4}$. Thus full saturation attains the maximum for these $h$ on every massless thermal field. Equation (1) extends the limiting statement to $m_N\to0$.

For every $h$ full saturation also gives the lower bound $-12\log h-3\int\log D(p)\,d^4p/(2\pi)^4$, and the scalar source gives zero as a second lower bound. Conversely the limiting logarithm vanishes for
$$
 h\ge\left(\int D(p)^{-1/2}\,\frac{d^4p}{(2\pi)^4}\right)^{1/2}.
$$
Indeed at the flat thermal field $A_0$ is invertible. In the polar factorization of $A_0^{-1}$ the two row costs squared are diagonals of $|A_0^{-1}|$ and $|(A_0^{-1})^*|$. Both coincide with the finite thermal momentum average of $D^{-1/2}$, scalar on each local spin-color fiber. The same diagonal costs apply after every site gauge rotation. The determinant Gram bound and its square root bound each inverse principal Pfaffian by the product of these row costs. Multiplying by $|\operatorname{Pf}A_0|$ restores all complementary coefficients. The finite average tends to its integral since $D^{-1/2}\le C/|p|$ near its only singularity and antiperiodic momentum shells have $O((j+1)^3)$ points. Even at equality the resulting norm multiplier has logarithm $o(V)$ since at most $12V$ rows occur.

The limiting normalized pressure is nonincreasing and $12$-Lipschitz as a function of $\log h$. Its zero set is a closed ray. Its left endpoint lies between $\exp[-\tfrac14\int\log D(p)\,d^4p/(2\pi)^4]$ and $(\int D(p)^{-1/2}\,d^4p/(2\pi)^4)^{1/2}$. The [rational quadrature bounds](verify_canonical_pressure_radii.py) place the former strictly above $49729/100000$ and the latter strictly below $13/25$.

For the first bound set $w_\mu=1-\cos p_\mu$. Then $D=2\sum_\mu w_\mu+2\sum_{\mu<\nu}w_\mu w_\nu$, with both sums over axes or axis pairs. In each variable $D=a-b\cos p$, $a\ge b>0$. For $n$ positive-octant midpoint angles $(j+1/2)\pi/n$, the discrete mean of $\log(a-b\cos p)$ exceeds its integral mean by $n^{-1}\log(1+e^{-2n\operatorname{arcosh}(a/b)})$. This follows by factoring $a-b\cos p$ as a constant times $|1-e^{-\operatorname{arcosh}(a/b)}e^{ip}|^2$ and multiplying over the roots of $z^{2n}=-1$. The integral of the log factor is zero by its power series or the limit from $a>b$. Apply this inequality in each variable. The code upper-bounds the resulting product at $n=8$ with rational endpoint powers. For the second bound use left endpoints in each positive-octant coordinate at $n=64$, by monotonicity of $D$. On the origin cell put $x=p/\pi$. The bound $D\ge4|x|^2$ gives an integral at most $2/(3n^3)$ by integrating $1/(2\max_\mu x_\mu)$. All other cells use the rational lower endpoint of $D$ and an outward square root.
