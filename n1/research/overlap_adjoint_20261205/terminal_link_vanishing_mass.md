# Terminal Haar mixing under a vanishing bare Majorana mass

Issue #305, adjoint overlap C14/C15. Li Botao, operator. OpenAI Codex, proof. Input main `58fbd7b0611039cd06e0ace8ca38b06991ee76a2`. For the [original terminal links and Haar measure](terminal_link_haar_limit.md) take $N=32b$, $V=N^4$ and $\beta/\log N$ in a fixed compact positive interval. Under the **original** massive vacuum and under the **complete physical terminal insertion at the same mass**, the joint law of all terminal gauge links tends in total variation to product Haar, uniformly over
$$
 (\log N)^{28}/N\le m\le1 .
$$
This includes $m=N^{-\alpha}$ for every fixed $0<\alpha<1$. The expectation of the conditional total variation given all unselected links also tends to zero for the sparse selection below. The physical fine mass $Nm$ still grows at the lower endpoint.

### Range of the massive fermion logarithm

The original normalized overlap obeys $\|1-D_m\|=(1-m)\|1-D\|\le1-m$. In the [weighted expansion of the logarithm](first_lift_local_action.md) use $1-D_m$ on the real collar. The sign pieces of degree $2n+1$ above a cutoff $K$ in the binomial series have norms bounded by $C(97/98)^n$ uniformly. Take $K=\lceil C_0(1+|\log m|)\rceil$ sufficiently large that their sum, even when weighted by $e^{\eta(2n+1)}$, is at most $m/16$ with $\eta=c_0m/(1+|\log m|)$. This follows by choosing $\eta$ below a fixed fraction of $-\log(97/98)$ first, then choosing $C_0$, and finally decreasing $c_0$. The finite head has norm at most $1-m+m/16$, and its weight $e^{\eta(2K+1)}$ is at most $1+m/8$ for sufficiently small fixed $c_0$. The weighted sum of the piece norms is at most $1-m/2$. Each piece is a path polynomial including the original seam. The absolute norm of the tail of the log series beyond total assigned length $s$ is at most
$$
 e^{-\eta s}\sum_{j\ge1\ {\rm powers}}(1-m/2)^j/j
       \le (1+|\log m|)C e^{-\eta s}.
$$
The physical log Pfaffian is half the real trace. Selecting links at spacing
$$
 R=\left\lceil C(1+|\log m|)(1+\log V)/m\right\rceil
$$
in the middle half of each terminal line makes its extensive log error at range $R-2$ at most $V^{-2}$ over the stated mass interval. Here $R=o(b)$ uniformly. The exact conditional vacuum law is therefore within density factors $e^{\pm2V^{-2}}$ of a product on the selected links. All single-link product factors below include the original gauge plaquettes.

Write $G_i$ for those values of selected link $i$ for which all six incident faces have chord at most a fixed small $\delta>0$. The expected fraction, on any one line, of selected links whose approximate conditional marginal assigns $G_i$ less than $1/2$ is at most $C/\beta$. Indeed $\mathbb E E/V\le C/\beta$ uniformly even at the small masses here: $p_m\ge p$ pointwise by the [mass polynomial](spectral_mass.md), $p_m\le1$, and the [massless pressure](massless_relative_pressure.md) gives $Z_0/Z_1\ge e^{-CV}$. The arbitrarily strong exponential pure gauge shell then transfers. Translation and the exact-to-product conditional comparison give the expected $G_i^c$ mass bound as in the [fixed-mass proof](terminal_link_haar_limit.md). With probability at least $1-C/\beta$, half the selected marginals on **every** line therefore have $G_i$ mass at least $1/2$.

### A one-link ball independent of inverse mass powers

Fix one of these marginals and other selected values at any admitted reference point. Its density relative to normalized Haar differs by at most factors $e^{\pm4V^{-2}}$ from the true normalized one-link conditional density with these other values fixed, by the uniform log approximation (or by taking the ratio of its two conditional weights). The true density has a point $u_0$ in $G_i$ of density at least $1/4$ eventually. Center a real exponential-coordinate cube there with half-side $w=c/(1+\beta)$, in three orthonormal fundamental Lie algebra directions, reducing the fixed $c$ as needed. All face collars on this cube are in a fixed compact subset of the strictly positive neighborhood of identity. The six gauge factors vary by log at most $C$ across the cube: the logarithmic collar gradients are bounded there and the Wilson log gradients are bounded by $C\beta$. The exponential chart and inverse are uniformly bi-Lipschitz there, for the ordinary group distance.

Complexify these three coordinates on a polydisc of fixed radius about zero. Use the analytic forward transport and its inverse on the backward hop. The perturbed Wilson kernel $H(z)$ is bounded in norm, its difference from the pinned real $H(0)$ has rank at most a fixed stencil constant, and $\|1-H(z)^2/49\|\le q'<1$ on a sufficiently small common polydisc. Every truncated sign polynomial of degree $2l+1$ differs from its value at zero by a matrix of rank at most $C(l+1)$ by telescoping its powers on the finite-rank range of $H(z)-H(0)$. Both omitted tails have norm at most $C(q')^l$. Thus the singular values of $D_m(z)-D_m(0)$ at position $a$ are at most $C e^{-c a}$ uniformly, including complex $z$. Since $\|D_m(0)^{-1}\|\le1/m$, the determinant inequality on singular values gives for the holomorphic one-link Pfaffian
$$
 \log\frac{|\operatorname{Pf}(CD_m(z))|}{p_m(u_0)}
 \le \tfrac12\sum_{a\ {\rm singular\ values}}
                \log(1+C e^{-c a}/m)
 \le C(1+|\log m|)^2 .
$$
Here $p_m(u_0)$ includes the other fixed links. The analytic skew relation follows by continuation of the real identity; the pointwise modulus bound follows from the determinant even at a complex zero. On the real cube this Pfaffian is strictly positive.

Taylor-expand the Pfaffian divided by $p_m(u_0)$, retaining powers up to $n$ in each of the three coordinates. Take the real part of the coefficients if needed. For large $N$ the cube half-side $w$ is at most one half of a fixed Cauchy radius. Geometric summation of the three omitted tails bounds the uniform error by $C e^{C(1+|\log m|)^2}2^{-n}$. Choose an integer $n\le C'(1+|\log m|)^2$, at least one, giving error at most $1/16$. The resulting real polynomial has absolute supremum at most the supremum of the positive normalized Pfaffian plus $1/16$. Its maximum is at least $15/16$ and controls its absolute supremum since its negative part is at most $1/16$. On the cube the ordinary univariate Markov inequality in each coordinate bounds its derivative by $n^2/w$ times its absolute supremum. Consequently an inward cube of side $c w/n^2$ adjacent to a maximizing point, or containing it on its boundary, has polynomial values at least three quarters of the maximum. This includes maxima on the edge of the large cube by choosing the inward coordinate directions separately. The normalized Pfaffian throughout the small cube is at least $1/2$. Its chart image contains a group ball of class-angle radius
$$
 h=\frac{c'}{(1+\beta)(1+|\log m|)^4}.
$$
The normalized pinned conditional density on the ball is bounded below by a positive constant by its value at $u_0$ and the controlled gauge variation. The approximate marginal therefore contains a translated uniform Haar-ball probability with mixture weight at least $c h^3$. Neither its center nor its shape outside this ball needs to agree across different selected links. This argument permits determinant zeros arbitrarily near the real configurations in *complex* directions.

### Conditional product and the complete terminal insertion

There are at least $c b/R$ selected links on each line. Given the unselected links in the typical event, every good marginal supplies its ball with independent mixture probability at least $c h^3$. The Chernoff bound leaves at least $c b h^3/R$ such draws on each line, except with probability $\exp[-c b h^3/R]$ up to a fixed terminal factor. The [central-ball convolution bound](terminal_link_haar_limit.md) proves the following upper bound on the mean conditional distance from product Haar under the original vacuum:
$$
 C/\beta+C V^{-2}+C\exp[-c b h^3/R]
        +C h^{-3/2}\exp[-c b h^5/R].
$$
On the stated interval, $h^{-1}\le C(\log N)^5$ and $b/R\ge c Nm/(\log N)^2$. Thus $b h^5/R\ge c Nm/(\log N)^{27}\ge c\log N$ and all four terms vanish uniformly.

For the complete terminal insertion $T_{b,m}$, the [original physical kernel](terminal_normalization_equivalence.md) has scalar $c_b^{r/2}$, shift $t=(bc_b)^{-1}$ and fixed terminal rank $r=12\cdot32^4$. At every fine field,
$$
 1\le\frac{T_{b,m}}{c_b^{r/2}p_m}
 =\left|\det(1+tQ_bD_m^{-1}Q_b^*)\right|^{1/2}
 \le (1+t/m)^{r/2}.
$$
The lower bound uses accretivity of the compressed inverse. The right side tends to one uniformly on this mass interval. The normalized conditional densities given the unselected links, and the marginal laws of those links, inherit the same upper and reciprocal lower factors. Thus the asserted mean total-variation limit also holds with the full physical terminal insertion, before integrating the terminal holonomies. This last comparison leaves the original zero-mass terminal source normalization open.
