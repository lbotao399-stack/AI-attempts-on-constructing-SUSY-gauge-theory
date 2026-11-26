# Conditioning a finite Wilson law on a reflected event

Fix a time cut of an SU(2) Wilson torus. Let $B$ be a gauge-invariant measurable function of positive-half links with $0\le B\le L$, where $L>0$. Write $\theta B(U)=B(\theta U)$ for its exact lattice reflection. Suppose $\langle B\,\theta B\rangle>0$, where brackets denote the normalized Wilson integral. Choose a spare positive-half spatial link $e$ and its reflected link $e'$ such that their incident plaquette neighborhoods are disjoint, lie strictly in their respective halves and avoid the supports of $B,\theta B$ and the chosen central probes. There is a gauge-invariant positive-half event $E$ such that for **every** integrable complex function $X$ of the links other than $e,e'$,
$$
 \big\langle X\mid E\cap\theta E\big\rangle
 =\frac{\langle B\,(\theta B)\,X\rangle}{\langle B\,\theta B\rangle},
 \qquad
 \Pr(E\cap\theta E)=\frac{\langle B\,\theta B\rangle}{L^2}.
 \tag{1}
$$
At a fixed preparation degree, number of copies, grid and translation, the finitely many occupied cells and central stencils fit in a bounded physical region. At all sufficiently large periods a spare spatial link and its mirror can be placed outside this region and away from both seams on every sufficiently fine mesh. [Finite plaquette energy and Wilson law](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Wilson/Law.lean)

Let $s$ denote the remaining links. For $u\in SU(2)$ write $H_e(u,s)$ for the sum of the original face prices on all plaquettes incident to $e$, with $u$ inserted at $e$. Define $H_{e'}$ by the same rule. Each face meets at most one of the chosen links. The energy is exactly $H_0(s)+H_e(u,s)+H_{e'}(v,s)$ for the two link values $u,v$. Product probability Haar measure and the Wilson exponential therefore give the conditional joint law
$$
 \frac{e^{-\beta H_e(u,s)}\,du}{\int e^{-\beta H_e(g,s)}\,dg}\,
 \frac{e^{-\beta H_{e'}(v,s)}\,dv}{\int e^{-\beta H_{e'}(g,s)}\,dg}.
 \tag{2}
$$
Both denominators are finite and strictly positive at every environment. Here $du$, $dv$, $dg$ denote probability Haar measure on SU(2). [Wilson product measure and positive density](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Wilson/Law.lean#L55-L87)

Choose a spatial plaquette through $e$ and let $r_e(u,s)$ be the ordinary trace of its fundamental holonomy. Its eigenvalues are $e^{i\phi},e^{-i\phi}$, so $r_e=2\cos\phi$ is real. At fixed $s$ the holonomy is a left and right translate of $u$ or $u^{-1}$. Under Haar its trace has density $\sqrt{4-r^2}/(2\pi)$ on $[-2,2]$, by the SU(2) class-angle density $(2/\pi)\sin^2\phi\,d\phi$ on $[0,\pi]$. The first density in (2) is strictly positive relative to Haar. Thus its trace distribution is atomless and gives positive mass to each open subinterval of $[-2,2]$.

Its conditional cumulative distribution and its value at the observed trace are
$$
 F_e(t,s)=
 \frac{\int \mathbf1_{\{r_e(g,s)\le t\}}e^{-\beta H_e(g,s)}\,dg}
      {\int e^{-\beta H_e(g,s)}\,dg},
 \qquad U_e=F_e(r_e(u,s),s).
$$
The numerator is jointly Borel in $(t,s)$ by parameter integration of the nonnegative Borel integrand. Both integrals depend only on the plaquette neighborhood of $e$. A site gauge transformation acts on the integration variable by left and right multiplication at the two endpoints. Haar measure is invariant under this change, and each incident face holonomy changes by conjugation. In particular $U_e$ is gauge invariant. For every $0<y<1$, continuity and strict increase give $\Pr(U_e\le y\mid s)=F_e(F_e^{-1}(y,s),s)=y$, with the same identity at $y=0,1$. [Endpoint gauge action](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Path.lean#L132-L148) · [Face conjugation](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Faces.lean#L47-L51)

Use $U_e\circ\theta$ for the second variable. A spatial link retains its positive orientation under time reflection. The mirror maps its incident faces to the incident faces of $e'$ and preserves their prices. Formula (2) consequently makes $U_e$ and $U_e\circ\theta$ conditionally independent and uniform at each fixed $s$. Define $E=\{U_e\le B/L\}$. Given $s$, both thresholds $B/L,(\theta B)/L$ are fixed, and
$$
 \Pr(E\cap\theta E\mid s)=L^{-2}B(s)(\theta B)(s).
$$
Integration against $X(s)$ and then against $1$ proves (1). The indicator of $E$ is gauge invariant, bounded, measurable and positive-half local. For each bounded positive-half gauge-invariant reflection test $V$ the conditioned Wilson reflection form equals the unconditioned form of $\mathbf1_E V$ divided by $\Pr(E\cap\theta E)$, hence is nonnegative. This positivity covers tests that use the spare links as well. [Wilson reflection symmetry](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Wilson/Symmetry.lean#L91-L108) · [Finite reflection positivity](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Slice/Reflection.lean)

**Four links for every source gauge group.** The funded gauge image $G$ is a closed subgroup of a finite-dimensional unitary group. By the closed subgroup theorem it is a compact Lie group. The source's simplicity hypothesis contains $[X,Y]\ne0$ for two generators in its matrix Lie algebra. In particular $X\ne0$ and $t\mapsto\exp(tX)$ lies in $G$ with nonzero derivative at zero. Thus $d=\dim G>0$. This argument also covers disconnected images. [Closed unitary image](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L22-L26) · [One-parameter generators](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/Lie.lean#L23-L27) · [Simplicity clause](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/Lie.lean#L178-L183)

At a spare positive-half site take the two spatial plaquettes in the $xy$ and $xz$ planes based there. Vary the outgoing $y$ and $z$ links at that site. The $xy$ holonomy contains the $y$ link exactly once and omits the $z$ link. The $xz$ holonomy contains the $z$ link exactly once and omits the $y$ link. With the surroundings fixed each holonomy is a fixed left and right translate of its own variable or its inverse. Under the two-link product Haar prior the pair of holonomies has probability Haar law on $G^2$. A site gauge transformation conjugates both by the same group element at their common base.

Write $G^2/G$ for the space of simultaneous-conjugation orbits. It is compact metrizable: minimize the product Frobenius distance between two orbits over simultaneous conjugation, which acts by isometries and has compact orbits. For a fixed pair $(g,h)$ its orbit is the smooth image of $a\mapsto(aga^{-1},aha^{-1})$ from the $d$-dimensional manifold $G$ into the $2d$-dimensional manifold $G^2$. In relatively compact coordinate charts this map is Lipschitz. Covering a bounded $d$-dimensional chart by cubes of side $1/m$ bounds the total $2d$-dimensional image volume by a constant times $m^{d}m^{-2d}$, tending to zero. Haar probability is a normalized smooth invariant volume. Thus every orbit has Haar-product measure zero.

To obtain a single measurable scalar, choose a countable basis $(O_j)_{j\ge1}$ of the orbit space and assign an orbit $z$ the value
$$
 \sum_{\substack{j\ge1\\\mathrm{basis\ sets}}}2\,3^{-j}\,\mathbf1_{O_j}(z).
$$
Different orbits have different values because the basis separates them and the first unequal term exceeds the sum of all later terms. Each level of the resulting scalar on $G^2$ therefore has Haar-product measure zero. Given the exterior of both pairs of spare links, the conditional Wilson density within a half is strictly positive relative to product Haar, including every incident plaquette that meets both links. Hence the scalar's conditional cumulative distribution is continuous. Even if it has gaps in its support, its value at the observed scalar is uniform: for $0<y<1$ use the rightmost $t\in[0,1]$ where the cumulative distribution equals $y$. Joint measurability, local gauge invariance and covariance of the reflected variable follow by the same parameter integration and endpoint Haar changes as in the two-link calculation.

Place the reflected pair in the other half, keeping the unions of incident plaquettes disjoint across halves and clear of the preparation and probes. The conditioned Wilson density factors between the two pairs because no face meets both halves' spare sets. Apply the threshold construction to these two conditionally independent uniforms. Equation (1) now holds for every integrable observable of the links outside the four, with the same event probability and reflection positivity. This extends the finite hard-event realization of the [phase preparation](positive_phase_preparation.md) to every funded group of the source.

**Two spare links for every source gauge group.** Keep the $xz$ plaquette as a local reference and denote its holonomy by $h$. Now vary only the outgoing $y$ link in the $xy$ plaquette and its time-reflected partner. Under the full product Haar prior, $h$ is Haar by integration over the outgoing $z$ link. The finite Wilson probability is absolutely continuous with respect to that prior. Write $G^0$ for the identity component and $C_G(h)$ for the subgroup commuting with $h$. If $\dim C_G(h)=d$, the closed subgroup $C_G(h)$ contains $G^0$, so $h$ commutes with all of $G^0$. The Lie algebra of this last centralizer is the center of the Lie algebra of $G$: differentiating conjugation by $\exp(tY)$ gives $[Y,X]=0$ for all generators $Y$, and conversely these exponentials generate $G^0$. The nonzero commutator in the source hypothesis makes the center a proper subspace. Therefore $C_G(G^0)$ has dimension less than $d$ and Haar measure zero. Almost surely $\dim C_G(h)<d$, simultaneously for both reference plaquettes.

At every such environment, a level set of the preceding orbit scalar, regarded as a function of the first holonomy $g$ at fixed $h$, is empty or one $C_G(h)$-orbit. Each such orbit has Haar measure zero in $G$ by the same lower-dimensional image argument. The single-link conditional distribution in (2) is again atomless after applying this scalar. The observed conditional cumulative distribution consequently gives a uniform variable almost surely given all links other than the two varied ones. The two half variables are conditionally independent. Formula (1) follows for every integrable function of all the other links, **including the reference plaquettes**. The four-link construction gives uniformity at every exterior, and this two-link construction gives the identical integrated result using almost-everywhere uniformity.

**Heavy adjoint Majorana field.** On the defining $SU(2)$ family, for the same event let $\nu$ be the conditional Wilson probability. If the positively oriented Pfaffian $P_m$ satisfies $e^{-\delta}\le P_m/e^c\le e^\delta$ pointwise, its conditional density relative to $\nu$ lies in $[e^{-2\delta},e^{2\delta}]$, since $\int P_m/e^c\,d\nu$ lies in the original interval. For every bounded complex $X$,
$$
 \left|\frac{\int P_m X\,d\nu}{\int P_m\,d\nu}-\int X\,d\nu\right|
 \le (e^{2\delta}-1)\|X\|_\infty .
$$
This estimate holds for every event of positive Wilson probability, uniformly in its probability. For a fixed raw word the single diverging mass sequence of the October comparison bounds its right-hand side by $C2^{-4N}$ times the product of its label coordinate norms at every covered cutoff. The same finite events therefore give the same limiting bosonic readings on the heavy trajectory. [Pointwise Pfaffian bound and the common mass sequence](heavy_gluino_recovery.md)
