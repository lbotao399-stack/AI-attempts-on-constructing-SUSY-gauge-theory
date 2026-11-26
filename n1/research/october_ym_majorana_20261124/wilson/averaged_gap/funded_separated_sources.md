# Separated fine sources at every funded October blocking stage

Use the actual sampled odd-ratio calendar of the recovered October Wilson family at fixed physical period. Integrate the final gauge field and clamp its fermion to zero at each nonempty prefix; also allow the original bare Wilson theory. Fix $0\le b_0<2/x$, where $x>2$ is the root of $\log x-\tfrac16\log56=1-1/x$. Take $m\ge-b_0/\beta$ at the bare Wilson stiffness $\beta$. Split $2j$ unit fine source rows, $j\ge1$, into two odd-sized groups whose supports lie in terminal-cell sets separated by graph distance $r$. For the bare theory a terminal cell is a fine site. If the $i$th row meets at most $s_i$ fine sites, its [heat-kernel weight](funded_spatial_row_heat_review.md) can be taken to be $w_i=\min(\sqrt\beta,s_i^{1/4})$ up to a constant depending on $b_0$. Then the integral of the supremum of the absolute oriented raw coefficient over these rows, divided by the signed vacuum partition at the same prefix, is at most
$$
C^j e^{-cr/\beta}\prod_{\substack{1\le i\le2j\\\mathrm{source\ rows}}}w_i .
$$
Constants are uniform in the source order, the funded prefix and the sufficiently large cutoff. Site-local bounded clovers may multiply the source rows. [Actual clamped precision and contact](funded_cell_source_bound.md) · [Forest mass interval](correlated_forest_mass.md)

**Auxiliary integration.** In the [adaptive forest estimate](funded_forest_mass_window.md) choose $b_0<u<2/x$. Let $d=u/\beta$ and let $P$ project onto the fine sites of the defective Neumann rectangles. Each such rectangle receives the on-site mass $d$. For the physical bare or clamped fine precision $A$ the auxiliary matrix $A+dP$ has
$$
\operatorname{Re}(A+dP)\ge\theta W+h'I,\qquad h'=((1-\theta)u-b_0)/\beta>0.
$$
Here $W$ is the covariant Wilson half-Laplacian and $\theta>0$ is fixed. For a nonempty prefix of total ratio $L$, the terminal penalty in $A$ is $L^{-1}Q_L^\dagger c_L^{-1}Q_L$. Each of its rows and columns stays within a single terminal cell. Its common contact determinant is independent of the mass modification. There are $M=6\operatorname{tr}_{\rm sites}P$ unit on-site skew pairs in $C_fP$, with $C_f$ the fine charge. The positive auxiliary probability includes the full contact and the auxiliary vacuum Pfaffian. Under it each specified collection of defective rectangles of total volume $v$ has probability at most $e^{-c_0v}$ by successive conditional tests. Each rectangle has volume between fixed positive multiples of $\beta^2$ and $\log N=O(\beta)$ for fine side $N$.

For any fixed $C_1$, the auxiliary expectation of $(1+C_1d)^M$ is bounded uniformly at large $\beta$. Indeed expand the product of $1+[(1+C_1d)^{6v_B}-1]\mathbf1_{\{B\ {\rm defective}\}}$ over rectangles of volume $v_B$. The sum of its nonempty terms is at most $\exp(N^4 e^{-c_2\beta^2})-1$ for sufficiently large $\beta$, since $6\log(1+C_1d)<c_0/2$. The same comparison with the absolute difference from the auxiliary vacuum gives a physical signed partition at least half the auxiliary partition for large $\beta$. These estimates hold on the bare input with the terminal factors omitted. [Conditional forcing and signed normalization](funded_forest_mass_window.md)

**Complex mass and distance.** Fix a realization of all gauge links and auxiliary flags. Divide the raw coefficient at
$$
A+(1-\zeta)dP
$$
by the positive auxiliary vacuum with the same charge normalization. Call this polynomial $p(\zeta)$. The contact cancels in the ratio. The finite Grassmann integral makes $p$ entire and $p(1)$ gives the physical raw coefficient relative to the auxiliary vacuum, including when $A$ is singular. On $|\zeta|=2$, expand the mass subtraction in the $M$ on-site pairs about $A+dP$. A selected pair costs at most $2d$ times a constant from its two one-site rows. The [mixed-row Gram bound](funded_spatial_row_heat_review.md#mixed-fine-sources) on the other rows gives
$$
\max_{|\zeta|=2}|p(\zeta)|\le C^j(1+C_1d)^M\prod_i w_i .
$$

Choose the fixed radius $\rho=\min(1/2,h'/(4d))$. On $|\zeta|=\rho$ the real part of the complex precision is at least $\theta W+3h'I/4$. Multiply the fine slots by $e^{\alpha D}$, where $D$ is the distance from the first terminal-cell set clipped above at $r$. It is zero on that set and $r$ on the other. The mass terms and terminal penalty commute with this multiplier. The fine Wilson hops change in norm by at most $8(e^\alpha-1)$, since a hop crosses at most one terminal-cell face. Set $\alpha=\log(1+h'/32)$. Both signs of this conjugation leave a lower form bound $H=\theta W+h'I/2$. For each of these matrices $B$ one has $\|H^{1/2}B^{-1}H^{1/2}\|\le1$ by accretivity of $H^{-1/2}BH^{-1/2}$. Thus the original heat estimate for $\|v_i H^{-1/2}\|$ and $\|H^{-1/2}C_f^{-1}v_i^T\|$ gives the same row costs on the complex circle. The choice of sign extracting the decay factor gives $Cw_iw_j e^{-\alpha r}$ for any crossing contraction. Transposes here are the physical Grassmann transposes; the charge is site-local.

On the inner circle form the skew matrix of the $2j$ normalized Wick contractions. Multiply its cross entries by $t\in[0,1]$, keeping its two diagonal blocks fixed. At zero its Pfaffian vanishes since both blocks have odd size. If $Z$ changes the sign of the rows of one group, the interpolated matrix is $(1+t)/2$ times the original plus $(1-t)/2$ times its congruence by $Z$. The two summands factor through the direct sum of two copies of the same contraction on the $H$-weighted space: multiply the original row and column factors by $\sqrt{(1+t)/2}$ on the first copy and by the signed $\sqrt{(1-t)/2}$ on the second. This preserves each row and column norm. Every complementary Pfaffian along the interpolation is therefore bounded by the product of the costs of its remaining rows, by the determinant Gram inequality. Differentiating the Pfaffian in $t$ leaves at most $(2j)^2$ crossing entries times those complementary Pfaffians. Integrating on $[0,1]$ and absorbing this count into $C^j$ gives the inner Wick bound $C^j e^{-\alpha r}\prod_i w_i$. The inner vacuum ratio is at most $(1+C_1d)^M$ by the previous on-site expansion with no external rows.

Hadamard's three-circle theorem at radius one, between $\rho$ and $2$, weights the inner logarithmic maximum by $\log 2/\log(2/\rho)>0$. Consequently
$$
 |p(1)|\le C^j(1+C_1d)^M
 \exp[-\alpha r\log 2/\log(2/\rho)]\prod_i w_i .
$$
This inequality is pointwise and uniform in the specified row unit balls. Since $\alpha\ge c/\beta$ for large $\beta$, its auxiliary expectation, followed by division by the physical signed partition, proves the result. On the unblocked input, two bounded local odd probes a fixed positive physical time apart have $r$ proportional to $N$. Even after a polynomial number of spatial sums and polynomial rescalings their contribution vanishes at least as fast as a polynomial times $e^{-c N/\beta}$. The upper bound does not fix the sign of either Ward determinant or its zero. [Independent AI scope review](funded_separated_source_review.md)

**Local complex mass and differentiated Ward probes.** Add a complex scalar mass $v_x$ at each fine site $x$. For a fixed sufficiently small $\epsilon>0$ the signed vacuum partition $Z(v)$ is zero-free on $\sum_{x\ {\rm fine\ sites}}|v_x|\le 2\epsilon$, uniformly in the prefix and cutoff. Indeed, expand $Z(v)/Z(0)$ in the six charge pairs at each site about the **physical real** mass. For the nonempty terms the preceding forest bound on absolute raw on-site coefficients gives
$$
\left|Z(v)/Z(0)-1\right|
\le\prod_{x\ {\rm fine\ sites}}(1+C|v_x|)^6-1
\le \exp\!\left(6C\sum_{x\ {\rm fine\ sites}}|v_x|\right)-1<1/2 .
$$
One uses the existing on-site bound for all even source orders, without a separation condition.

Insert the same diagonal mass in $p(\zeta)$. On the outer circle the on-site expansion costs the additional factor $\prod_x(1+C|v_x|)^6$ even on sites already carrying a mass correction, by the triangle inequality for their combined mass. On the inner circle the one-site heat estimate gives
$$
\|H^{-1/2}|v|H^{-1/2}\|\le
\sum_{x\ {\rm fine\ sites}} |v_x|\,
\|\mathbf1_x H^{-1}\mathbf1_x\|\le C\sum_{x\ {\rm fine\ sites}}|v_x|.
$$
Here $|v|$ multiplies by $|v_x|$ and $\mathbf1_x$ is the site projection. The clipped distance commutes with $v$. Decrease $\epsilon$ once so the complex mass changes the weighted lower form bound from $H$ to at least $H/2$. The same three-circle calculation now gives the separated exponential bound with the same dependence on $r,j,s_i$, after division by $Z(v)$. The integrated complex correlator of any fixed mass-independent row insertions is holomorphic on this ball.

At points of the smaller ball of radius $\epsilon$, let $v_1,\ldots,v_p$ be fine mass directions with $\|v_i\|_1=\sum_x|(v_i)_x|$. Cauchy's inequalities in polydiscs with radii $\epsilon/(p\|v_i\|_1)$ give the previous separated bound times
$$
p!\,C^p\prod_{\substack{1\le i\le p\\\mathrm{mass\ directions}}}\|v_i\|_1 ,
$$
since $p^p\le e^p p!$. A zero direction gives zero derivative. A uniform bare-mass derivative costs $CN^4$ per differentiation, apart from the displayed factorial. Thus every fixed mass derivative of a polynomially rescaled, separated bare Ward channel still vanishes at fixed positive physical time throughout this strict mass window. This statement applies to the elementary correlators entering the Ward determinants. Division by a vanishing determinant requires its own lower bound.

**Fine-site separation within large terminal cells.** At real mass and fine-site separation at least $\sigma N$, $\sigma>0$ fixed, the absolute raw coefficient for two bounded local gluino rows divided by the physical signed partition is at most $C_\sigma\beta^{13}/N^4$ at every prefix. On fields with no defective rectangle, the bare inverse at a fine-site endpoint and its adjoint have sitewise $\ell^1$ norm at most $C\beta^{5/2}$. In fact the exponentially weighted column has $\ell^2$ norm at most $C\sqrt\beta$ by putting one singleton row in the heat bound, and the squared reciprocal weights sum to at most $C\beta^4$. For $U=L^{-1/2}c_L^{-1/2}Q_L$ a single fine-site endpoint has coefficient at most $\sqrt{\ell/L}L^{-2}$ in its unique parent cell, with $\ell$ the last odd ratio. The Woodbury identity for the update $U^\dagger U$ changes the bare two-endpoint inverse by at most $C\beta^5(\ell/L)L^{-4}$, since $(I+UD_W^{-1}U^\dagger)^{-1}$ has norm at most one by accretivity. For $L>N/(A\beta^2)$ this is at most $C_A\beta^{13}/N^4$. For $L\le N/(A\beta^2)$ the terminal distance is at least $\sigma N/L-4$, so choose the fixed $A$ large enough to make the earlier exponential at most $N^{-5}$. The defective fields contribute at most $C e^{-c\beta^2}$ in the absolute raw integral, from the nonempty terms of the auxiliary subset estimate and the probability of any defect. Summing over a spatial sink slice costs at most $N^3$. Each unrescaled separated clover Ward channel is therefore at most $C\beta^{13}/N$, even when both fine sites lie in one large terminal cell. Additional physical rescalings must be accounted for separately. [Endpoint and support estimates](funded_separated_source_review.md#local-fine-sources-at-fixed-physical-separation-even-within-a-terminal-cell)
