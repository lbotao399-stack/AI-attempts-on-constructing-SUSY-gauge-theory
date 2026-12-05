# Matching the gauge action across sewn cuts in the unrestricted massless law

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, calculation. Along the physical trajectory, the ratio of the inverse coupling $\beta$ to $\log N$ stays in a fixed compact subinterval of $(0,\infty)$, where $N$ is the fine lattice side. At the cuts $t=0,N/2$ of the [two-copy exchange](two_copy_source_sewing.md), there are $6N^3$ spatial links based on these two slices. Both slices are fixed by the preceding temporal reflection. Under the **unrestricted massless physical top law** on each independent history, the [finite-tolerance matched pairs](matched_terminal_history_pairs.md) assign probability at least $e^{-C_\eta N^3\log N}$ to an event where the two sewn gauge fields are admitted and the product of their original gauge weights differs from its input value by a factor between $e^{-C/N^2}$ and $e^{C/N^2}$. The same assertion holds for independent original massless vacua. This is a surface cost for the gauge part of the massless comparison. At positive physical mass there is also a surface lower bound for the full common-weight integral below.

### Quantitative collar margin

Use the fundamental angular distance on $SU(2)$ and write $\theta_*=2\arcsin(1/480)$. The single bump $f$ of the [gauge regulator](gauge_weight.md) is supported at angles at most $\theta_*$, and the convolution $w$ is positive exactly for angles $\theta<2\theta_*$. With $s=2\theta_*-\theta$ small and positive, one has
$$
 c s^3 e^{-C/s}\le w(U)\le C e^{-c/s},\qquad
 |\nabla\log w(U)|\le C(1+s^{-2}).
 \tag{1}
$$
For the lower bound use a Haar ball of radius $s/4$ about the midpoint of the geodesic from $1$ to $U$. Both bump arguments have angle at most $\theta_*-s/4$. In the exponent of $f$, the denominator $1-4\cdot240^2\sin^2(\theta/2)$ vanishes to first order at $\theta_*$. This gives the stated positive lower value on that ball. Conversely both arguments in a nonzero integrand have angle at least $\theta_*-s$ by the triangle inequality, giving the upper estimate. For the differentiated factor write $f=e^{-q}$. Its derivative in any unit link direction has modulus at most $Cq^2 e^{-q}$ on the interior, since the undivided denominator has bounded derivative. In the convolution integral split the differentiated argument at $q=K/s$. Below that threshold the derivative costs at most $C(K/s)^2w$. Above it, $q^2 e^{-q}\le C e^{-q/2}$ gives integrated cost at most $Ce^{-K/(2s)}$. Divide by the lower side of (1) and choose $K>2C+2$ for the exponential constant of that lower bound. Compactness supplies a bounded log gradient on the remaining interior away from the boundary.

With probability at least $1-e^{-cN^5}$ all fine face angles of one nonlinear physical history are at most $2\theta_*-N^{-5}$ for sufficiently large $N$. Indeed after stripping the common $e^{6\beta V}w(1)^{6V}$, any single face outside that margin costs $Ce^{-cN^5}$ and the other normalized gauge factors are at most one. There are $6V$ possible faces, $V=N^4$. For the zero-mass vacuum or top density the remaining fermionic weight is at most one and its partition is at least $e^{-CV(1+\log\beta)}$ in these units by the [full-tree lower integral](electric_energy_small_deviations.md). The same proof applies to $p_m,T_{B,m}$ for $0<m\le1$ and $G_3(m)$ for $0<m\le1/\sqrt3$: $p_0\le G_3(m)\le p_m\le1$ by the scalar mass formula; $T_{B,m}\ge c_B^{r/2}p_m$ by the positive inverse formula and $T_{B,m}\le1$ by the rank estimate for $D_m+t_B Q_B^*Q_B$, using $\|D_m\|\le1$. All lower multiplicative constants depend only on the fixed physical terminal rank.

### Product Haar matching at the two time slices

Record the original $6N^3$ spatial link matrices on those slices in the two inputs *before* reflecting either copy. Restrict each input probability to the collar margin just proved. For any $0<\delta\le1$, apply the ball-intersection proof of the [matched-pair bound](matched_terminal_history_pairs.md) to all these readings, with ball radius $\delta/2$, in addition to the rooted terminal readings of fixed tolerance $\eta$. Use the actual link frames on the two slices. Root conjugations are averaged only on the terminal readings, leaving all slice coordinates as recorded. Take the tensor product of the two intersection kernels before the Haar square estimate; the restricted reading distribution can have arbitrary correlations or singularities. Split into index labels for the massless top law, and use the single zero label for the ordinary massless vacuum. Consequently the unnormalized top-pair expectation of $H$ times the two collar indicators and the indicator that all slice distances are at most $\delta$ is bounded below by
$$
 (1-e^{-cN^5})^2\,\frac{v^d}{J}
 \left(\frac{\delta-\sin\delta}{2\pi}\right)^{6N^3}.
 \tag{2}
$$
Here $v,d,J,H$ are defined in the matching proof. This also lower bounds the normalized matched probability because $\mathbb E H\le1$. At positive mass use just the terminal conjugation-averaged kernel, without splitting by index; positivity of the mass then permits charges larger than the massless terminal rank. No reflection invariance of the input terminal-source law is used.

Assign links to time halves by their initial positive-orientation site, as in the original exchange. In a mixed plaquette crossing from one time half to the next, the two temporal links and the initial spatial link come from a single copy. Only the spatial link on the arriving slice changes relative to that copy's original face. Temporal reflection fixes the spatial links on each of the two arriving slices pointwise in their coordinate labels and orientation. Their angular matching in (2) therefore changes each such face matrix by distance at most $\delta$ by bi-invariance. All other face weights are permuted unchanged or inverted under reflection. Take $\delta=N^{-15}$. Along the comparison geodesic in the changed link the collar slack is at least $N^{-5}/2$. The Wilson log derivative is at most $C\beta$; (1) bounds the collar log derivative by $C N^{10}$. The log ratio of the two paired gauge weights is thus bounded in absolute value by
$$
 C N^3(\beta+N^{10})N^{-15}\le C'/N^2 .
$$
Since $\delta-\sin\delta\ge c\delta^3$ on this interval, (2) proves the stated surface probability. Frame matching here is just a positive-Haar-volume sufficient event in the original integration; gauges of the two copies are independent.

### Full positive-mass common integral

Write $s_m=p_m w_\beta$ for the positive-mass vacuum density and $s_m^{\rm sew}(U,V)$ for its product on the two outputs. With $\overline K$ the terminal matching kernel alone, put
$$
 \frac{\int \overline K\min\{s_m(U)s_m(V),s_m^{\rm sew}(U,V)\}\,dU\,dV}
      {(\int s_m\,dU)^2}
 \ \ge\ \exp[-C_\eta N^3(\log N+[1+\log(1/m)]^2)] .
 \tag{3}
$$
Indeed on the event just obtained the [arbitrary-field surface bound](sewn_massive_surface_bound.md) controls the fermion factors, and the gauge log discrepancy costs $C/N^2$. Integrate its pointwise lower comparison with the weight from (2), now without the index labels. The same inequality holds for $G_3(m)$ throughout its stated mass range, and for $T_{B,m}$, by the positive-mass terminal extension of that surface bound. At $m=1/N$ the log loss is $O_\eta(N^3\log^2 N)$ uniformly over the unrestricted integral. On the original massless top law the gauge conclusion and (2) still hold. The sewn massless Pfaffians can be zero on pairs satisfying the gauge comparison, and (3) at zero mass remains open.
