# Joining reflected gauge boxes in the original thermal vacuum integral

Issue #305, C14/C18. Li Botao, operator. OpenAI Codex, derivation. Input main `35deed18`. Use the original $N=32b$, $b=3^j$, $V=N^4$, and $\beta=4\log N/K_0$ with fixed $K_0>0$. For the massless vacuum $Z_0$, pure-gauge partition $Z_1$, complete physical top integral $Z_T$, identity-field Pfaffian $p(1)$, and fixed terminal rank $r=12\cdot32^4$, the following hold for sufficiently large $N$:
$$
 \log\frac{p(1)Z_1}{Z_0}\le C V\frac{1+\log\beta}{\beta^{1/5}},
 \qquad 2^{-r/2}\le\frac{Z_T}{Z_0}
 \le\exp\!\left[C_r V\frac{1+\log\beta}{\beta^{1/5}}\right].          \tag{1}
$$

### An open box with its full gauge weight

Divide the [original gauge weight](gauge_weight.md) by its common central value on every face. Its Wilson factor is $\exp[-\beta\|1-U_f\|^2/2]$ in the fundamental chord, and its smooth central collar factor is between zero and one and equals one at the identity. Choose $L$ as the largest ternary power at most $\varepsilon\beta^{1/5}$, with $\varepsilon>0$ fixed below. The torus tiles by identical open boxes of $L^4$ sites and $N/L$ is even. Let $Z_{\rm box}$ be the shifted integral over internal links and faces. Dropping every crossing face bounds the shifted $Z_1$ above by $Z_{\rm box}^{V/L^4}$.

Let $m$ count the internal off-tree links for the increasing-coordinate tree of one box. At least half of $Z_{\rm box}$ obeys
$$
 \sum_{f\ {\rm internal\ faces}}\|1-U_f\|^2\le K L^4/\beta              \tag{2}
$$
for an absolute $K$. To prove this, restrict each off-tree log to its $\beta^{-1/2}$ ball. Each face has chord at most $4\beta^{-1/2}$ and each collar is bounded below by a positive constant. The box integral is at least $e^{-CL^4}\beta^{-3m/2}$. In the upper estimate, halve the Wilson exponent on all faces, retaining the other half for the cost of violating (2). The integral of the first half is at most $z(\beta/2)^m$, where $z(v)$ is the one-face Haar integral of $e^{-v\|1-U\|^2/2}$. For this, choose direction 4 as sweep axis, fix the internal axial links, and condition on all transverse links in the initial slice. Each successive layer of transverse links is bijectively replaced by its mixed plaquettes through Haar translations and inversion. Recursively repeat for the initial slice in directions 3 and 2. At each dimension the unused axial links together with the final one-dimensional chain form a spanning tree: the axial segments join each site to its unique projection on the initial slice. Thus the number of independent retained faces is exactly $m$. This Haar argument concerns the box law before gauge fixing and applies to gauge-invariant face weights. The one-face angle density $2\sin^2\theta/\pi$ and $1-\cos\theta\ge2\theta^2/\pi^2$ give $z(\beta/2)\le C\beta^{-3/2}$. The ratio of the omitted tail to $Z_{\rm box}$ is at most $\exp[(C-K/4)L^4]$. Choose $K$ first.

In the tree frame every link chord is bounded by the sum of the chords of at most $3L$ distinct faces. Indeed, move its appended edge past the later coordinate segments of its root path. Each exchange inserts a conjugated plaquette. For a given internal $ij$ face, $i<j$, the positive extra $i$-edge fixes its base $i$-coordinate, so at most $L^3$ such paths use that face. Cauchy–Schwarz along a path, followed by these column counts when summing over links, gives on (2)
$$
 \max_e\|1-U_e\|\le C\sqrt K L^{5/2}/\sqrt\beta,\qquad
 \sum_{e\ {\rm internal\ links}}\|1-U_e\|^2\le C K L^8/\beta.          \tag{3}
$$
Choose $\varepsilon$ sufficiently small that every principal link log in (3) has length at most the fixed $d_*$ of the [complex Pfaffian estimate](quadratic_pfaffian_comparison.md). The log and chord lengths are comparable there.

### A common boundary bin

Record the positive tangential links of each of the eight boundary faces of the box in this tree frame. There are at most $CL^3$ recorded links. Partition $SU(2)$ into measurable cells of diameter at most $\beta^{-1}$, with at most $C\beta^3$ cells, by a chord net and its Voronoi cells. Some single choice of bins for all recorded links therefore carries, jointly with (2), at least $Z_{\rm box}\exp[-CL^3(1+\log\beta)]$. Use that same choice for independent internal fields in every box.

Number the boxes in each coordinate consecutively from zero. Reflect the internal coordinate of each odd-numbered box in that direction, taking inverses on reversed edges. Reflect its tree with it. Internal weights preserve their values because all faces are central and inversion symmetric. Use product Haar in these independent tree frames, including on every crossing bond between neighboring boxes. This gauge fixing is exact by successive Haar translations of the site frames on each rooted tree; it also transforms the endpoints of crossing bonds. Restrict every crossing bond to its identity ball of radius $\beta^{-1}$. Each costs at most $C(1+\log\beta)$ in negative log Haar mass and there are at most $CV/L$ of them.

A face crossing a single seam has two tangential edges in neighboring boxes. They pull back to the same reference boundary edge with the same orientation along the positive tangential axis, including any common inversion. Their group distance is at most $\beta^{-1}$ regardless of their individual values. Together with the two crossing bonds this gives chord at most $3\beta^{-1}$. A face crossing two seams consists of four crossing bonds and has chord at most $4\beta^{-1}$. Evenness of $N/L$ includes the periodic closing seams. The Wilson and collar log losses on these faces are at most $C/\beta$ per face, by smooth positivity near the identity. Let $\mathcal E$ be the resulting joined domain. Its original shifted **pure-gauge** integral is at least
$$
 Z_{\rm box}^{V/L^4} e^{-CV(1+\log\beta)/L}
 \ \ge\ Z_1^{\rm shifted} e^{-CV(1+\log\beta)/L}.                    \tag{4}
$$
No determinant or spin data have been reflected. The physical fermion below is on the single original torus.

### Inserting the massless Pfaffian

For the independent link logs $X$ on $\mathcal E$, (3) gives
$$
 \max_e|X_e|\le d_*,\qquad
 \sum_{e\ {\rm independent\ links}}|X_e|^2\le C V L^4/\beta.
$$
Apply (2) of the [quadratic Pfaffian estimate](quadratic_pfaffian_comparison.md) to all links scaled by the same complex $z$. The resulting holomorphic function $\operatorname{Pf}(CD(U(z)))/\operatorname{Pf}(CD_0)$ equals one at zero. Its log modulus is bounded above by $CVL^4/\beta$ on $|z|\le4$. For $1-\beta^{-2}\le t\le1$ all internal face chords on the scaled configurations are at most $\sqrt K L^2/\sqrt\beta+C\beta^{-2}$ by (2), and crossing chord bounds increase by at most $C\beta^{-2}$. Thus the faces lie inside the strictly positive central collar at large $N$. Throughout the real disk diameter the uniformly small link chart can also be chosen to stay in the admitted neighborhood by further decreasing $d_*$. On the interval the physical Pfaffian is nonnegative. Equation (3) of the [positive thermal ray calculation](massless_relative_pressure.md) gives its mean on that interval at least
$$
 p(1)\exp[-C V L^4(1+\log\beta)/\beta].
$$
That calculation applies Jensen's formula on the disk, removes its zeros by Blaschke factors, and applies Harnack's inequality. The log cost per zero on an interval of width $\beta^{-2}$ is at most $C+2\log\beta$.

Integrate this mean over $\mathcal E$ with its original pure-gauge weight. At fixed $t$ set $Y=tX$. The Euclidean Jacobian in this direction is at most $t^{-12V}\le e^{CV/\beta^2}$. The exponential-coordinate Haar densities at $X$ and $tX$ are uniformly positive with bounded logarithmic derivatives. The shifted fundamental Wilson log weights change by at most $C\beta|1-t|$ per face and the collar log weights by at most $C|1-t|$ there. Thus the integral of the Pfaffian at $tX$ against the gauge weight at $X$ is at most $e^{CV/\beta}$ times the *full* original massless integral. This bound uses positivity after changing variables on the image $t\mathcal E$. It requires no scaling invariance of the selected boundary bins. With (4) and restoration of the common scalar,
$$
 \log\frac{p(1) Z_1}{Z_0}
 \le CV\left[\frac{1+\log\beta}{L}
        +\frac{L^4(1+\log\beta)}{\beta}+\frac1\beta\right].
$$
The stated ternary choice of $L$ proves the first bound in (1). For the other bounds combine it with the [unrestricted quadratic top estimate](quadratic_pfaffian_comparison.md) and the [exact original contact inequality](terminal_normalization_equivalence.md). The remaining condition for a cutoff-independent bound at this resolution is $\sup_N Z_T/Z_0<\infty$.
