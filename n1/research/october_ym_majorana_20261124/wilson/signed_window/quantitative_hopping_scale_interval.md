# An explicit accumulated matter response at logarithmic physical running

On the cubic $N^4$ original lattice take $g^2=K/\log N$, $K>0$, and $m$ in the [signed microscopic window](sign.md) with $|m|\le C_0g^2$. This includes $m=0$. Use the [complete signed Cartan hopping Hessian](uv_hopping_full_susceptibility.md) $Q_N(R;A)$ for a smooth compactly supported real one-form $A$ in a fixed root generator. There is a numerical power controlling the scale directly. For $1\le R\le g^{-1/6}$ one has
$$
 |Q_N(R;A)-Q_\infty(R;A)|
  \le C_{A,K,C_0}\big(\sqrt g\,R^3+g R^6\big)+o(1),               \tag{1}
$$
where $Q_\infty$ is the complete free infinite Wilson Hessian with the same sampled source and the displayed $o(1)$ is uniform in this whole range. Thus its integrated physical response for $R=\lfloor g^{-1/6}\rfloor$ satisfies
$$
 Q_N(R;A)=
 \frac{\log\log N}{72\pi^2}
 \int_{\mathbb R^4}\sum_{\substack{\mu<\nu\\{\rm coordinate\ planes}}}
             (\partial_\mu A_\nu-\partial_\nu A_\mu)^2\,d^4x+O_{A,K,C_0}(1).
 \tag{2}
$$
For every $R_N\to\infty$ with $R_N=o(g^{-1/6})$, including $R_N=(\log N)^\eta$ for each fixed $0<\eta<1/12$, the absolute error in (1) vanishes. The complete uncut fixed-ratio scale change is then $(\log\rho)/(6\pi^2)$ times the same integral for every fixed $\rho>0$. In particular this holds at $R=g^{-1/6}/\log(1/g)$, with $\log R/\log\log N\to1/12$. Equations (1)–(2) hold also for the [plaquette-force susceptibility](uv_hopping_gauge_force_identity.md) in the original signed measure. The fraction of the physical logarithmic interval $\log N$ covered by these comparisons tends to zero.

**Local inverse with a rate.** Move the spin seam away from the patch and use the original ordered-coordinate tree from its root. The positive good event is $H_0>d_0I$ from the [microscopic sign theorem](sign.md). Write $G_U=D_W(U,m)^{-1}$ in the rooted frame on this event and $G_0$ for the massless free infinite Wilson inverse. Use the absolute vacuum probability for expectations restricted to the good set; by the signed comparison its normalization and the original signed normalization differ by $1+O(\varepsilon)$, $\varepsilon\le C\exp[-c_K(\log N)^2]$. Each face has an absolute second moment $\mathbb E\|U_P-I\|^2\le Cg^2$, uniformly in position and orientation, by the [one-face exponential bound](rooted_plaquette_reflection.md). For the rooted-frame positive link $U'_e$ at a point $y$ in the patch,
$$
                 \big\|\operatorname{Ad}U'_e-I\big\|_{L^2}
                         \le Cg(1+|y|).                              \tag{3}
$$
The path to $y$ appends the marked coordinate step and returns by the tree path to its neighbor. Slide this one step successively past the later-coordinate segments in the ordered path. It uses at most the sum of their lengths elementary plaquettes. The remaining collinear steps cancel exactly, including negative coordinates. Telescoping unitary factors and Minkowski's inequality give (3). The inverse edge satisfies the same bound.

Suppose $|x|,|w|\le C_A R+2$. Let $L=\lceil g^{-1/2}\rceil$ and use the free inverse row $G_0(x-y)$ multiplied by a smooth spatial-and-temporal lattice cutoff equal to one at $|x-y|\le L$ and zero at $|x-y|\ge2L$. Its product with $D_W(U,m)$ equals the site delta row plus an error. The cutoff commutator error is bounded by $CL^{-4}$ supported at distance between $L-2$ and $2L+2$ from $x$, since $|G_0(z)|\le C(1+|z|)^{-3}$ and the cutoff changes by $C/L$ on an edge. The remaining hopping and mass errors at $y$ have entrywise good-set $L^2$ bounds
$$
 C(1+|y-x|)^{-3}\left[g(1+R+|y-x|)+|m|\right]                    \tag{4}
$$
by (3) and the finite number of neighbors. Coordinate norms can be changed by fixed constants on this finite-dimensional lattice. Eventually the two marked sites lie inside the cutoff's one region and the torus seam is outside all the operations. Multiplying this exact row identity on the right by $G_U$ compares its $(x,w)$ entry to $G_0(x-w)$.

To estimate the errors in that product use the [accretive factorization and scalar heat domination](local_pfaffian_force.md). On the good set, any error row $u$ satisfies
$$
 |uG_U e_w|^2\le C\, (|u|,(H_{\rm sc}+d_0)^{-1}|u|),
$$
where $H_{\rm sc}$ is the periodic scalar nearest-neighbor Laplacian with symbol $\sum_\mu(1-\cos k_\mu)$ and $|u|$ collects the sitewise Euclidean row norms. The input delta costs a fixed constant. The Fourier inverse on the right has nonnegative position entries by its positive walk expansion. Cauchy–Schwarz over the absolute good-state law consequently bounds the expected quadratic form by the same scalar expression in the pointwise $L^2$ norms from (4) or the cutoff bound. This step permits gauge-dependent error rows.

For an envelope bounded by $h$ on a ball of fine radius $b\ge1$, the square root of this scalar form is at most
$$
               C h\left(b^3+\frac{b^4}{N^2\sqrt{d_0}}\right).
$$
In the low nonzero Fourier modes $|k|\le1/b$ the row transform costs $C h b^4$ and the normalized reciprocal-Laplace sum there is at most $C b^{-2}$ by four-dimensional annuli. The high modes cost $C b^2\|u\|_2^2\le C h^2 b^6$ before the square root. The remaining constant mode gives the displayed second term. Here $d_0^{-1}\le C_K(1+\log N)$, and $b\le C L$, so the second term is absorbed in the first. Applying this bound to the boundary row gives $C/L$. Applying it to (4) in dyadic balls of radii $2^j\le C L$, with the envelopes on their shells, and summing the form norms gives
$$
 \|1_{\rm good}(G_U(x,w)-G_0(x-w))\|_{L^2}
       \le C\{L^{-1}+gL+[g(1+R)+|m|]\log(2L)\}
       \le C_{A,C_0}\sqrt g .                                      \tag{5}
$$
All spin and color choices have bounded finite multiplicity. This estimate is uniform on the whole stated range of rows and separations, including the local entries multiplied by the actual link transport in a first or second hopping derivative.

**Complete two-link contraction.** On the good set Wick-contract the original four-gluino insertion at the two source links. Its bubble is the sum of a fixed number of products of two entries of $G_U$ times the transported vertex matrices; there is also the product of the two one-link traces. A one-link trace at flat links with a single color generator is zero. A marked transport or its inverse differs from identity in $L^2$ by $C_A g(1+R)$, by (3), and is bounded pointwise as an orthogonal matrix. The good-event local inverse estimate bounds every entry of $G_U$ in absolute value by a fixed constant. Absorb the marked transports into the nearby entries of the two factors. Their differences from the free entries have $L^2$ norm at most $C_A\sqrt g$ by (5). Each free cross entry at link-center displacement $z$ costs $C(1+|z|)^{-3}$; each conditional one-link trace costs $C_A\sqrt g$ in $L^2$. Hence the integrated two-edge bubble error costs $C_A[\sqrt g(1+|z|)^{-3}+g]$, and the disconnected product costs $C_A g$. At coinciding links the seagull has only one inverse entry, so its additional error is $C_A\sqrt g$. The first derivative of the complete normalized integral vanishes identically by global color rotation. The exceptional two- and four-field minors are estimated directly by the [all-source exceptional bound](separated_odd.md) or its comass proof on the bad set; the cost per term is $C\varepsilon d_0^{-2}$ for fixed small coupling. This uses the complementary minors even when the vacuum Pfaffian vanishes. The same bad vacuum comparison controls the free constant multiplied by the signed gauge law.

There are $O_A(R^4)$ marked links of weight $O_A(R^{-1})$. Relative displacements in their common support have $\sum_{|z|\le C_AR}(1+|z|)^{-3}\le C_A R$. The two-edge and seagull sums therefore cost $C_A(\sqrt g R^3+g R^6+\sqrt g R^2)$; the bad-set bound times $C_A R^6$ tends uniformly to zero. This proves (1). The [full free susceptibility expansion](uv_hopping_full_susceptibility.md) then gives (2) and the finite-step limit, with $\log(g^{-1/6})=(\log\log N-\log K)/12$.

On this same mass window the original [separated odd-source estimate](separated_odd.md) damps open gluino propagation at lattice separations $N^\alpha$ for every fixed $\alpha>0$ faster than any inverse power of $N$. A physical critical interval with a surviving fermionic sector must use mass tuning outside this window. The two-link hopping Hessian includes an even conditional one-point covariance, whose long-distance behavior does not follow from that odd-source estimate.
