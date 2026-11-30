# Independent check of the folded fundamental-cycle observations

Issue 149, positive Wilson–Majorana endpoint. Reviewed [the terminal-cycle calculation](../physical_period/terminal_cycle_angles.md) against the original final-step noise and the unrestricted physical Gram estimates.

**Which links are independent.** Fix the incoming field, every predictor and site tag, and every actual terminal tree link. The conditional link law before fixing the tree is a product. Its chord factors therefore keep their original translated central law after fixing the tree links. In the rooted loop $A V_e B$, the tree transports $A,B$ are fixed and only the chord $V_e$ varies. For its predicted center $Q_e$, the character mean in dimension $k$ is
$$
\chi_k(AQ_eB)\,I_k(z)/I_1(z),\qquad z=\beta\,\mathrm{penalty}>0 .
$$
The scalar occurs once. Any overlap of tree paths is already fixed. A connected four-dimensional periodic graph with $V_c$ sites has $4V_c-(V_c-1)=3V_c+1$ chords, counting the positive bonds with their lattice labels even when the graph has loops or parallel bonds. Marginalizing the tags can correlate the chord observations. [Original one-link multiplier](october_class_bits.md)

**Independent angle calculation.** Let $\alpha$ be the conjugacy angle of the predicted loop center. For an outgoing loop angle $\theta$, polar integration of the translated law over the sphere of axes gives its density in $d\theta$,
$$
\frac{2\sin^2\theta}{\pi}\,
\frac{e^{z\cos\alpha\cos\theta}}{2I_1(z)/z}\,
\frac{\sinh(z\sin\alpha\sin\theta)}{z\sin\alpha\sin\theta}.
$$
Each quotient takes its continuous value at zero. To obtain the folded density in $dv/\pi$, evaluate this expression at $(j\pi+v)/(2L)$ for even $j$ and $((j+1)\pi-v)/(2L)$ for odd $j$, sum over the inverse branches $0\le j<2L$, and multiply by $\pi/(2L)$. Continuity supplies the values at $0,\pi$. For $L\ge2$ the Haar folded density is one. Indeed its nonconstant cosine coefficients involve only $\chi_{2Lh\pm1}$ with dimension greater than one. For every finite $z>0$ the translated law dominates Haar times $e^{-z}/(2I_1(z)/z)$. Its folded density is consequently strictly positive throughout the interval.

The coefficient of $\cos(hv)$ in the density is $2\mathbb E\cos(hv)$ for each integer $h\ge1$. Since $2\cos(2Lh\theta)=\chi_{2Lh+1}(\theta)-\chi_{2Lh-1}(\theta)$, this gives precisely the difference in the draft. For $n\ge1$ the dimension times its Bessel ratio is at most $(z/2)^{n-1}/(n-1)!$ by termwise comparison of the two Bessel series. Absolute uniform convergence follows for every fixed $z$. With $s=2L-2$ and $0<\rho=ez/(2s)<1$, the series bound is
$$
\sum_{\substack{h\ge1\\\mathrm{cosine\ modes}}}
  [\rho^{2Lh}+\rho^{2Lh-2}]
  =\frac{(1+\rho^2)\rho^s}{1-\rho^{2L}} .
$$

**Joint observations.** With single-angle error $\epsilon<1$, the conditional density of any $r$ chosen chord angles is between $(1-\epsilon)^r$ and $(1+\epsilon)^r$. Integrating tree values, tags and earlier kernels preserves the two pointwise bounds. Dominated convergence preserves continuity in the angle vector at fixed fine input. Integration against any nonnegative measurable test of finite positive uniform integral gives the same likelihood ratio bounds. This includes nonrectangular sets of arbitrary positive uniform volume. At a prescribed point the continuous positive density specifies the posterior there, equivalently the limit over shrinking neighborhoods.

**Physical normalization.** Use $m=1/2592$, $M=\log(1+m)$ and $t=N/3$. If the likelihood divided by its uniform reference is within $\eta<1$ of one at every input, direct normalization on the unrestricted positive law gives, for any integrable row $X$,
$$
|\mathbb E_{\rm obs} X-\mathbb E X|
\le\frac{2\eta}{1-\eta}\mathbb E|X|.
$$
The fixed-field temporal sheet bound at $u=t,t\pm1$ and the point source with spatially summed sink give $|X|\le C_m N^{3/2}e^{-Mt}$. For final stiffness bounded by a fixed power of $1+\log N$ and $L=\lceil aN/\log N\rceil$, $a>0$, the joint error at $r\le3N^4+1$ has upper logarithmic rate $-2a$ per $N$. Since the smaller unrestricted least Gram eigenvalue $\lambda$ satisfies $\log\lambda=-Mt+o(N)$, the same rate holds for the change of each row in units of $\lambda$ and of each vacuum-normalized independent-history product in units of $\lambda^2$. This is an absolute product error in those units even when a signed product cancels. The original slope limit gives eventual strict negativity of the Hermitian part of the conditioned centered derivative, and the original Gram lower bound gives strict positivity of the Hermitian part of the conditioned Gram. [Fieldwise temporal bound](../physical_period/two_endpoint_slabs.md) · [Physical frequency and slope](positive_endpoint_frequency.md)

There is a common extension to joint selection across two initially independent histories. At fixed fine inputs their conditional angle densities multiply. For any single joint observation on both vectors the same likelihood proof uses $r_1+r_2$ angles. Apply the normalization inequality to the ordered product of the two unaveraged rows, bounded by $C_m N^3 e^{-2Mt}$. This proves the same error rate for its posterior expectation. A product of the two separately normalized posterior means is obtained when the two observations factor.

The [explicit physical Gram floor, (8)](positive_endpoint_quantitative_window.md), also gives a smaller sufficient folding order. Put $H=\lfloor\beta^{1/2048}\rfloor$, $\beta=4\log N/K$, $K>0$, and use $L=\lceil cN/(H\log N)\rceil$ with $c>0$. Then the factorial tail and the polynomial chord count yield $\log\eta\le-(2c+o(1))N/H$. The floor gives $\lambda^{-1}\le C_m g^{-2} e^{Mt}H^6 e^{8(t-H)/H}$. Thus
$$
\limsup_N\frac{H}{N}\log
 \frac{|\mathbb E_{\rm obs}X-\mathbb E X|}{\lambda}
 \le -2c+\frac83,\qquad
\limsup_N\frac{H}{N}\log
 \frac{|\mathbb E_{\rm obs}(X_1X_2)-\mathbb E(X_1X_2)|}{\lambda^2}
 \le -2c+\frac{16}3 .
$$
The first error vanishes for $c>4/3$ and both vanish for $c>8/3$. These bounds preserve the original restriction to the positive endpoint and leave its physical electric–magnetic ordering open.

**Averaging private tree links on a terminal torus of side at least three.** Fix the incoming field and all final-step tags. At this stage the actual tree bonds still carry independent translated noises. The tree-conditioned density is a product of factors $1+u_e$, one per observed chord, with $|u_e|\le\epsilon$. Expand the product, then average the tree bonds. In every character trace the common tree path from the root conjugates the loop between the two branches. Cyclicity removes this path and its inverse exactly. The remaining edges form the simple fundamental cycle of the chord.

For an irreducible unitary representation $D_d$ of dimension $d$, integrating an actual link $V$ of predicted center $Q$ gives
$$
\mathbb E D_d(V^{\pm1})=\frac{I_d(z)}{I_1(z)}D_d(Q^{\pm1}).
$$
The inverse formula follows by taking the adjoint. In the coefficient of an individual harmonic, the chord has already supplied one multiplier. A tree edge in just one of the selected simple cycles appears once in that trace and nowhere in any other trace of the term. Holding the other edges fixed therefore extracts its multiplier, irrespective of its position or orientation in the ordered character. Each residual character has absolute value at most its dimension.

Write $b=\rho^s$. Each additional individual multiplier is bounded by $b$ since $d-1\ge s$. The dimension times the first multiplier in each trace is summable over its two harmonic series with total at most $\epsilon$. A linear term has at least two private tree edges since every cycle has length at least three. For two distinct cycles their symmetric difference contains both chords and has even degree at every vertex. It is a nonempty union of edge-disjoint cycles in a simple graph, hence has at least three edges. At least one of these private edges is a tree edge. Consequently the linear and quadratic terms are bounded after integration by $\epsilon b^2$ and $\epsilon^2 b$ per choice, respectively. Absolute convergence justifies integration term by term. For an independent finite check, all 11,664 spanning trees of the periodic $3\times3$ square graph give 116,640 fundamental cycles and 524,880 unordered fundamental-cycle pairs. Exactly 31,104 cycles have length three and exactly 31,104 pairs have symmetric difference of size three.

The terms of degree at least three are bounded before tree averaging by the binomial tail. Thus the joint density after tree averaging differs from one everywhere by at most
$$
r\epsilon b^2+\binom r2\epsilon^2 b+
\frac{(r\epsilon)^3e^{r\epsilon}}6 .
$$
For $L=\lceil aN/\log N\rceil$ this yields upper logarithmic rate $-6a$ for the likelihood and the same physical row and product errors. For $L=\lceil cN/(H\log N)\rceil$ the two displayed rate bounds above improve to $-6c+8/3$ and $-6c+16/3$. Thus $c>4/9$ suffices for the rows and $c>8/9$ for the products. The stronger statements concern observations of the angles, with the actual tree links integrated. Conditioning additionally on arbitrary specified tree-link values retains the original one-chord estimate. For two independent histories the same argument applies on the disjoint union of their terminal graphs.

**The fourth multiplier on a terminal torus of side at least four.** The graph has no triangles. A single cycle has at least four private links, and the symmetric difference of two cycles has at least four private links. Consider a cubic term with one dimension $d_i=2Lj_i\pm1$ fixed for each of its three traces. The three distinct chords form a forest. Choose a leaf vertex $x$ of this forest. Exactly one chord meets $x$ and its dimension is denoted by $d_*$. Leave unfixed all the tree bonds incident at $x$ used by these three simple cycles. Their number $p$ is at most five, since each visiting cycle uses two incident bonds, and one of the at most six occurrences is the chord. Fix the other tree bonds and the final-step tags. Write $F$ for the product of three characters on the predicted chords and actual tree bonds, with the three explicit chord multipliers taken outside the integral.

Let $h$ act at $x$ by left multiplication on outgoing links and right inverse multiplication on incoming links. Gauge invariance gives $F(h\cdot V,Q)=F(V,h^{-1}\cdot Q)$ for the $p$ tree variables $V$ and the three predicted chords $Q$. In the right-hand side only the unique chord at $x$ carries $h$, once in the dimension-$d_*$ trace. Let $K(V)$ be the product of the $p$ normalized one-link densities. Haar invariance gives
$$
\int dV\,K(V) F(V,Q)
=\int dV\int dh\,K(h\cdot V)F(V,h^{-1}\cdot Q).
$$
For each fixed $V$ the dependence of $K(h\cdot V)$ on the unit quaternion $h$ is an exponential of a linear functional. Each incident-link exponent is $z\langle h,q_i\rangle$ for a unit quaternion $q_i$, since multiplication, inversion and conjugation of unit quaternions act orthogonally on their coordinates. Write $A=q_1+\cdots+q_p$ and $Z(z)=2I_1(z)/z$, $Z(0)=1$. Then
$$
K(h\cdot V)=\frac{\exp[z\langle h,A\rangle]}{Z(z)^p},\qquad
\int dh\,K(h\cdot V)=\frac{Z(z|A|)}{Z(z)^p}.
$$
Dividing by this last integral leaves the translated central law of stiffness $z|A|\le5z$. Integrating the sole $h$-dependent trace therefore supplies the scalar $I_{d_*}(z|A|)/I_1(z|A|)$, bounded by $(5\rho)^s$ when $5\rho<1$, including the Haar limit at $A=0$. The residual character product has magnitude at most $d_1d_2d_3$. The $h$-normalizer has integral one over $dV$, by Haar invariance and the normalization of $K$. Thus summing the cubic harmonics costs at most $\epsilon^3(5\rho)^s$ per triple. The resulting full density error satisfies
$$
r\epsilon b^3+\binom r2\epsilon^2b^2+
\binom r3\epsilon^3(5\rho)^s+\frac{(r\epsilon)^4e^{r\epsilon}}{24}
\ \ge\ \sup |f-1| .
$$
For $L=\lceil aN/\log N\rceil$ the upper logarithmic rate becomes $-8a$. For $L=\lceil cN/(H\log N)\rceil$ the row and product upper rates become $-8c+8/3$ and $-8c+16/3$, respectively. Hence $c>1/3$ suffices for the rows and $c>2/3$ for both errors.

**Sharpness for the likelihood.** Take one October step on identity incoming links. At these links every tag preserves each constant adjoint color, by the [original-frame argument on reducible inputs](compact_october_predictor.md). Thus each prediction is central. Choose a terminal tree containing three edges of an elementary square, by extending that three-edge path to a spanning tree. The remaining chord has that square as its simple cycle. The odd dimensions $d=2L-1$ and $d+2$ both have character equal to the dimension on a central element. Writing $q_k=I_k(z)/I_1(z)$ at fixed $z>0$, the first nonconstant cosine coefficient of the square marginal is
$$
(d+2)q_{d+2}^4-dq_d^4,\qquad
\frac{q_{d+2}}{q_d}\le\frac{(z/2)^2}{(d+1)(d+2)} .
$$
The inequality follows termwise from the Bessel series. The absolute coefficient divided by $dq_d^4$ tends to one. The first Bessel term gives $I_d(z)\ge(z/2)^d/d!$. The upper factorial bound above gives $\log q_d=-d\log d+O_z(d)$. For $L=\lceil aN/\log N\rceil$ the coefficient thus has logarithmic rate $-8a$ per $N$. Its magnitude is at most twice the sup norm of the marginal density error, which in turn is bounded by the sup norm of the full joint density error. Together with the upper bound this proves equality of rates for this family. The same result holds for $(1+\log N)^{-C}/C\le z\le C(1+\log N)^C$ with fixed $C\ge1$, because $\log z=o(\log N)$ and $\log I_1(z)\le z=o(N)$ in the lower bound. Saturation here concerns the likelihood of the original one-step kernel on flat input.

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 30, 2026.
