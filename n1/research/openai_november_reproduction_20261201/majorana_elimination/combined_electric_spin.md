# The combined spin of distinct electric bonds meeting a vertex

Li Botao, human operator. OpenAI Codex, calculation. [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), Wilson–Majorana B08/C14. Use the original signed thermal transfer at $3\mid N$, $N\ge36$, $\beta=4\log N$, and every $|m|\le1/2592$. The [physical source pressure comparison](endpoint_maxwell_ward.md) supplies the signed normalization needed by the November reflected-source method. At one spatial vertex select a fixed subset of its six distinct incident bonds. On each bond use the color rotation at that endpoint, left multiplication on an outgoing link, inverse right multiplication on an incoming link. Simultaneously they give one unitary representation of $SU(2)$ whose Hermitian generator is the sum of the selected outward generators. Denote its Casimir by $C_S=J_S(J_S+1)$ on the total-spin-$J_S$ subspace.

Let $c$ have entry $+1$ for a selected positive outgoing bond and $-1$ on the canonical positive bond underlying each selected incoming incidence, on their temporal faces in the same slab. Write $\Pi$ for the infinite-lattice exact-curl projection on these canonical face coordinates. In the positive electric spectral probability with the signed vacuum denominator,
$$
 \frac{(2J_S+1)^2}{\beta}\ \Longrightarrow\ |H|^2,\qquad
 \mathbb E H^i H^j=\delta^{ij}\,c^T(I-\Pi)c.                         \tag{1}
$$
Here $H$ is a centered real Gaussian three-vector in the Euclidean color basis. More generally a fixed list of edge-disjoint such subsets at different vertices in the slab has the joint squared-norm law with color covariance $c_i^T(I-\Pi)c_j$ between its subsets. The spatially averaged $C_S/\beta$ tends to $3c^T(I-\Pi)c/4$ in each fixed thermal $L^p$, uniformly over the full mass interval.

## Class rotations in the original kinetic kernel

Average the simultaneous rotations over the conjugacy class of $g=\cos\theta+\sin\theta\, n$ with $n$ a unit imaginary quaternion of uniform axis, $\theta=t/\sqrt\beta$ and $t$ any fixed nonnegative real. The resulting self-adjoint contraction commutes with the product kinetic convolution and the Gauss projection. Haar averaging and the $SU(2)$ character formula give on each spin
$$
 D_S(t)=\frac{\sin((2J_S+1)\theta)}{(2J_S+1)\sin\theta} .
$$
At removable singularities use the continuous character. In temporal gauge write $U,V$ for the lower and upper spatial links with positive coordinate orientation. At the common upper endpoint use the plaquette $VU^{-1}$ on an outgoing link and $V^{-1}U$ on an incoming link. Write each as $q_e+w_e$ in real and imaginary quaternion parts. Rotating $V$ to $gV$ or $Vg^{-1}$ respectively left-multiplies these loops by $g$. The ratios of the two Wilson weights on that face use the class average of
$$
 \exp\left[\beta(\cos\theta-1)\sum_{e\in S}q_e
        -\beta\sin\theta\, n\mathbin{\cdot}\sum_{e\in S}w_e\right].
                                                                    \tag{2}
$$
The choice $g^{-1}$ gives the same class average. The expression is positive in coordinates, gauge invariant after axis integration, and keeps the original time holonomy under the physical projection. On one block take the product of (2)'s axis averages for the edge-disjoint stars, with independent axes and their own fixed $t_i$. Call this coordinate ratio $R$, and call the product of their commuting relative operators $D$.

As in the [sparse electric pressure proof][transform], mark disjoint translates of this entire fixed block on a grid of positive limiting density in every thermal slab. Each true marked factor is $I+vD$, positive for $|v|<1/2$ since $D$ is a self-adjoint contraction. In the path integral each copy contributes $1+vR$. The positive coordinate majorant $1+vR+v^2R^2$ dominates its absolute value. For every fixed $t_i$, (2) and $|w_e|^2\le2(1-q_e)$ bound $R^2$ by $\exp[C_{t,X}+\epsilon\beta\sum_{e}(1-q_e)]$ for any fixed $\epsilon>0$, with a constant depending also on $\epsilon$ and the finite block. Thus both the tilted positive energy bound and the uniform clipped-Pfaffian upper comparison in [equation (1) of the endpoint proof](endpoint_maxwell_ward.md) apply. The normalized true log pressure has second derivative at least a negative constant independent of $N,m$ by the same tangent-kernel argument: $(\log(I+vD))''=-D^2(I+vD)^{-2}\succeq-4I$ per block. Its zero-source derivative is the exact grid density times the electric expectation of $D$.

For the pure upper secant subdivide the torus into the open boxes of the [pure pressure proof][pure]. Arrange the sparse block copies inside their spatial boxes up to a fixed boundary strip. Boundary-crossing temporal blocks cost $O(1)$ each on dropping their weights by the preceding exponential bound with $\epsilon<1/2$ and disjoint faces. On each retained small-link chart all link logarithms have norm at most $R_0=C b^4\sqrt{\log\beta/\beta}$, where $b=\lceil(\log\beta)^2\rceil$. Transport to the chosen common endpoint is along a fixed finite path inside the block. The difference of $\sqrt\beta w_e$ from the oriented Gaussian curl there costs $C\sqrt\beta R_0^2$ per face. Also $q_e=1+O(R_0^2)$, $\beta(\cos\theta-1)=-t^2/2+O_t(\beta^{-1})$ and $\sqrt\beta\sin\theta=t+O_t(\beta^{-1})$. These replace (2) up to a multiplicative $e^{o(1)}$ uniformly in all axes (the sine correction times $\sqrt\beta |w_e|$ also tends to zero). The logarithmic derivative of $1+x+x^2$ with respect to scaling $x$ is bounded on the real axis. Hence the corresponding pure log-majorant error per site tends to zero. The discarded large-action tail is suppressed by the Wilson weight after the same Young bound on $R^2$.

For Gaussian curl $Z$ of covariance $\Pi$ in each of three independent colors the block ratio is now the axis integral of
$$
 \exp\left[-\tfrac12\sum_i t_i^2 |S_i|
       -\sum_i t_i\, n_i\mathbin{\cdot}(c_i^T Z)\right].             \tag{3}
$$
In a finite box use its open curl projection. For nonnegative integers $k\le48$ the Gaussian $k$th moment of (3) after axis averaging is bounded by $\exp[(k^2/2)\sum_i t_i^2|S_i|]$, by Jensen, disjoint support and the projection norm bound. The Gaussian Hölder inequality on disjoint blocks from the [original transform proof][transform] uses the full temporal-face block covariance $I/24\preceq\Pi_X\preceq I$. The lower bound comes by prescribing the spatial edge potentials on one time endpoint of the selected faces; its extension has squared curl norm at most 24 times their squared norm. It places no lower bound on $c^T(I-\Pi)c$. Applying Hölder with power 24 to $1+vR+v^2R^2$ bounds the log pressure per block by $v\mathbb E R+O(v^2)$. The constants are uniform over the finite boxes. The open-box projections converge for this spatially averaged test by the same Hilbert–Schmidt coupling to the periodic projections, using bounded Lipschitz truncations followed by the uniform Gaussian moments. Fixed finite offsets then give (3) with the infinite projection. The pure denominator restores its own boundary links as in the cited proof. Both signs of $v$ in the semiconvex secants determine the zero-source derivative, uniformly on the mass cap.

Gaussian integration of (3) therefore gives the actual limiting expectation of the product of the class multipliers as
$$
 \int\exp\left[-\frac12\sum_{i,j}t_i t_j(n_i\mathbin{\cdot}n_j)
           c_i^T(I-\Pi)c_j\right]\prod_i dn_i .                       \tag{4}
$$
The double sum runs over the marked subsets, and each sphere measure is the uniform probability. The identity uses $c_i^Tc_j=0$ for distinct disjoint supports and $c_i^Tc_i=|S_i|$. The cross covariances in (4) are retained.

## Positive spin laws and the physical spatial average

On the joint spin subspaces $C_S\le |S|\sum_{e\in S}C_e$, by the squared-vector form inequality. Each individual $C_e$ commutes with $C_S$. The [one-link uniform integrability](endpoint_maxwell_ward.md) gives tightness and uniform integrability of $(2J_S+1)^2/\beta$. On compact scaled labels the class multiplier tends to the sinc of $t(2J_S+1)/\sqrt\beta$, with $\operatorname{sinc}(x)=\sin(x)/x$ and value one at zero. For any subsequential joint limiting radii, attach a fresh independent uniform sphere direction to each. Their joint characteristic function then equals the product-sinc expectation at the lengths of its Fourier arguments. Formula (4) gives that same characteristic function for the radii of Gaussian vectors with the claimed cross covariance and fresh independent directions. Uniqueness followed by taking norms proves (1), including singular covariance matrices.

For the spatial average choose $M$ disjoint translates of the subset at fixed grid spacing in a finite spatial box, taking $N\to\infty$ first. Their limiting one-color covariance matrix $G$ satisfies $0\preceq G\preceq |S|I$ by disjointness and $0\preceq I-\Pi\preceq I$. The limiting variance of the block mean of $C_S/\beta$ is
$$
 \frac{3}{8M^2}\operatorname{Tr}(G^2)\le\frac{3|S|^2}{8M}.
$$
Uniform integrability of each fixed summand gives convergence of the first absolute deviation. Averaging the block over all spatial translates is exactly the full spatial mean. The subset Casimirs at different roots commute, including at opposite ends of a common bond, where the two actions are left and right translations. Jensen and then $M\to\infty$ give convergence in $L^1$. The prior [slab moment estimate](electric_slab_moments.md) and the same Casimir domination give bounded moments of all fixed orders for this spatial mean. Interpolation yields the asserted $L^p$ limits. By the [propagated current estimate](physical_current_root_contact.md) these scalar replacements hold inside the separated translation-invariant physical histories, including their centered clock differences. The [individual contacts and exact enclosures](distinct_electric_clover.md) apply this result to actual clover leaves.

[transform]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_electric_plaquette_transform.md
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
