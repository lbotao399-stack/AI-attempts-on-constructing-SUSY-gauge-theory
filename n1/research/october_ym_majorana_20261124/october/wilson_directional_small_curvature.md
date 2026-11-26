# Direction-dependent small curvature in the Wilson–Majorana source measure

On the periodic four-torus of side $N$, put $V=N^4$. The gauge energy $E$ is the sum over its $6V$ positive elementary faces of $1-\operatorname{tr}_{\bf2}(U_p)/2$, and $dH$ is product probability Haar. Let $F_k$ be the comass of the physical $2k$-row complementary thermal adjoint-Majorana Pfaffian tensor and $Z_m$ the signed vacuum partition, for $|m|\le1/2592$ and $0\le k\le6V$. Take $N,\beta\to\infty$, $\log\beta=o(N)$ and $0<\epsilon<1$ with $\epsilon\to0$. No relative rate between $\epsilon$ and $N$ is needed. For fixed $0<\rho\le1$, take a translated box with $b=\lfloor\rho N\rfloor$ vertices along each axis and its nonwrapping internal faces. For $\rho=1$ one can also include all periodic faces.

Assign each of the six unoriented coordinate planes $ij$ a fixed exponent $w_{ij}\ge0$. For every face $p$ of that plane inside the box, require

$$
\|I-\operatorname{Ad}U_p\|\le\beta^{-1/2}\epsilon^{w_{ij}}.
$$

Here the norm is the Euclidean operator norm on the three adjoint colors. Denote this event by $B$. Independently for each plane, one may replace its maximum by the root mean square over its box faces, or omit its condition if $w_{ij}=0$. Among the sixteen spanning trees on the four direction labels choose one, $T$, maximizing the sum of its three plane exponents. Uniformly in the indicated masses and source degrees,

$$
\lim\frac{1}{V\log(1/\epsilon)}
\log\frac{\int_B F_k(U)e^{-\beta E(U)}\,dH(U)}{Z_m}
=-3\rho^4\sum_{\substack{ij\in T\\\text{tree edges}}}w_{ij}.
\tag{1}
$$

The same limit holds for pure Wilson probability, and with each adjoint chord replaced by the fundamental chord $[2-\operatorname{tr}_{\bf2}(U_p)]^{1/2}$. For a single specified plane of exponent one, the rate is $-3\rho^4$. For two distinct planes of exponent one it is $-6\rho^4$, including two planes with no common axis. Three planes forming a triangle still give $-6\rho^4$, whereas three planes connecting all four axes give $-9\rho^4$. Equal weights one on all six planes recover the known whole-torus coefficient $-9$ at $\rho=1$. The [previous uniform maximum theorem](../wilson/signed_window/adjoint_curvature_small_ball.md) also gives the normalization and interpolation inputs below. The [magnetic-scale counting estimate](../wilson/mass_root/physical_smooth_plaquette_tail.md) allows the small faces to be chosen after observing the configuration. Equation (1) concerns prescribed planes and regions.

**Upper bound.** Root $T$ at any direction. Conditional on the complete parent-direction links, the plaquettes of a child-parent plane away from the last parent slice are successive changes of variables in independent child links along open parent lines. Keeping the first child link on the line, its next value is determined by the preceding child link, the two parent links and the plaquette, by left and right translations and possibly inversion. This preserves probability Haar. Integrating the child directions in leaf-first order consequently gives product Haar on the $3(N-1)N^3$ selected plaquettes. There are $(b-1)^2b^2$ internal selected faces per tree plane when the box starts at zero, by translation invariance. The full periodic version contains at least these faces. This is the direction-tree version of the triangular link integrations in the [October axial forest](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/RANK/Axial.lean). Its fixed sweep has $3V-3$ charged faces; the open lines here omit at most $3N^3$ seam faces to permit arbitrary direction trees.

Retain the Wilson factors on these selected faces. For a tree plane with weight $w>0$, exponentiate its mean-square constraint with multiplier $\beta\epsilon^{-2w}$ on its selected internal faces. The cost is at most $e^{N^4}$ per plane, including the periodic version. For an $SU(2)$ eigenangle $\alpha$ the probability Haar density is $(2/\pi)\sin^2\alpha\,d\alpha$ on $[0,\pi]$ and the adjoint chord is $2|\sin\alpha|$. On each half of the angle interval, $\sin\alpha$ is bounded above and below by fixed multiples of the distance to its nearest endpoint. The resulting integral per internal selected face is at most $C\beta^{-3/2}\epsilon^{3w}$, also for a fundamental chord by using the cap at zero and its Gaussian tail. The remaining selected Wilson factors cost at most $C\beta^{-3/2}$ each by the same formula with $1-\cos\alpha$. Use $F_k\le13^{6V}$ and the signed lower partition bound $\log Z_m\ge-(9/2)V\log\beta-C(V+N^3\log\beta)$. Writing $D=\log(1/\epsilon)$ yields

$$
\log\frac{\int_B F_k e^{-\beta E}dH}{Z_m}
\le-3(b-1)^2b^2 D\sum_{\substack{ij\in T\\\text{tree edges}}}w_{ij}
+C(V+N^3\log\beta).
$$

**Lower bound.** Split each direction into its $N^3$ straight periodic lines. For direction $i$ write every link on an open line as $U_i(x)=h_i(x)h_i(x+e_i)^{-1}$, setting the first frame on the line to $I$. On its closing link insert a rim between the two frames. Recovering successive frames and finally the rim from the links is a triangular probability-Haar change of variables. Thus all noninitial frames and all $4N^3$ rims are independent Haar. The construction uses four separate frames at an interior site before taking their relative products.

At every site with all four coordinates nonzero keep the root frame unrestricted. For each oriented edge $i\to j$ of $T$ use the independent relative frame $h_i(x)^{-1}h_j(x)$. In the box restrict its fundamental eigenangle to $c\beta^{-1/2}\epsilon^{w_{ij}}$. Outside the box use $c\beta^{-1/2}$ on each relative frame. At sites with a zero coordinate, restrict each available frame itself, and restrict every rim, to $c\beta^{-1/2}\epsilon^{\max w_{ij}}$. There are at most $20N^3$ such restricted coordinates including rims. Choosing a maximum-weight tree ensures every edge on the tree path from $i$ to $j$ has weight at least $w_{ij}$: replacing a lighter path edge by $ij$ would increase the tree weight. The angular distance between $h_i(x)$ and $h_j(x)$ is therefore at most $3c\beta^{-1/2}\epsilon^{w_{ij}}$ at every box vertex, including the boundary vertices with directly restricted frames. At all other vertices it is at most $3c\beta^{-1/2}$.

In a plaquette word the four frame changes, one at each corner, are just these relative products, up to conjugation in the cyclic trace or chord. Closing links contribute at most four additional rims of the indicated small radius. The group triangle inequality and $2|\sin\alpha|\le2\alpha$ give all six pointwise requirements for $c\le1/40$. At every face of the full torus the fundamental eigenangle is at most $16c\beta^{-1/2}$, hence $\beta E\le C V$. When all restricted variables are at their centers, all directions have a common frame at each site, including $I$ at the coordinate boundary. The whole link field is pure gauge for every value of the unrestricted root frames.

Each varied frame coordinate changes at most the eight incident links, through left or right translations. A rim changes one link. The physical tensor has trigonometric degree at most $24$ in any single link on a translated great circle. Substituting a common great-circle parameter in up to eight of its links gives degree at most $192$: expand successively in each of the at most eight independent circle variables, then set their parameters equal. The inverse frame on the opposite link reverses the parameter and preserves this bound. The [one-coordinate interpolation inequality](../wilson/signed_window/adjoint_curvature_small_ball.md) thus applies with degree $192$ and a numerical constant. Integrating one restricted variable at a time bounds the integral of the tensor norm below by the product of its Haar ball volumes times $e^{-CV}F_k(I)$. Gauge covariance of the full comass and invariance of the thermal spin seam give the stated center value, independently of the unrestricted roots. The cited free thermal bound is $F_k(I)\ge e^{-CV}$ uniformly. For pure Wilson take the constant tensor one.

There are $(N-1)^4$ unrestricted root frames out of the original $4V$ independent variables. Each of the three relative frames occurs $(b-1)^4$ times inside the box at sites with all coordinates nonzero. The remaining boundary and rim coordinates contribute at most $C N^3(1+\log\beta+D)$ to the negative logarithm. A ball of eigenangle $s\le1/8$ has Haar volume at least $c' s^3$. The signed upper partition bound $\log Z_m\le-(9/2)V\log\beta+C(V+N^3\log\beta)$ now gives

$$
\log\frac{\int_B F_k e^{-\beta E}dH}{Z_m}
\ge -3(b-1)^4 D\sum_{\substack{ij\in T\\\text{tree edges}}}w_{ij}
-C[V+N^3(1+\log\beta+D)].
$$

Both divided errors vanish by $D\to\infty$, $\log\beta=o(N)$ and $N\to\infty$. Along the October fixed-period funded $SU(2)$ family, $\beta/\log N\to11/(3\pi^2)$ for the normalized fundamental trace price. Its selected finite gauge law is exactly this pure Wilson measure. The uniform funded bare law gives $\beta/\log(1/a)\to11/(3\pi^2)$ at arbitrary volume labels, where $a$ is the lattice spacing and $N\ge1/a$, so the size condition also holds there. Inserting $F_k$ and using $Z_m$ produces the joint gauge–Majorana integral specified above. For a prescribed set of planes at weight one and all other weights zero, the number of paid edges equals four minus the number of connected components, including isolated direction labels. [Finite-measure identification](OctoberSU2.lean) · [Selected coupling](selected_lattice_curvature.md) · [Direction-tree and frame replay](check_directional_small_curvature.py)

**Spatially varying thresholds.** More generally give each plane a bounded nonnegative Riemann-integrable function $w_{ij}$ on the unit coordinate torus. At each face with lower base $x$ require the pointwise adjoint or fundamental chord bound $\beta^{-1/2}\epsilon^{w_{ij}(x/N)}$. In the normalization of (1) the limit is

$$
-3\int_{[0,1]^4}\max_T\sum_{\substack{ij\in T\\\text{tree edges}}}
w_{ij}(z)\,d^4z .
$$

For a fixed rectangular partition of the torus, put each lattice vertex in exactly one half-open rectangle. Drop faces crossing cuts in the upper estimate. All remaining edge sets from distinct rectangles are disjoint. Within each rectangle choose a maximizing tree for its six infima. Along each parent line use successive child-link differences only where all four vertices of the face belong to that rectangle, fixing the initial child link in each open line. In a rectangle with $n_i$ vertices along axis $i$ there are exactly $(n_i-1)(n_j-1)\prod_{k\ne i,j}n_k$ such faces of plane $ij$. Thus the three tree planes retain three times the vertex count up to a total $C N^3$ for this fixed partition. The preceding upper estimate gives minus three times the sum of the rectangle volumes multiplied by their maximizing infimum weights.

For the lower estimate use the six suprema and their maximizing tree separately at the interior vertices of each rectangle. At vertices within one lattice step in each coordinate of any cut face, use the smallest permitted radius $c\beta^{-1/2}\epsilon^{\max_{ij}\sup w_{ij}}$ on every relative frame, or on the available individual frames at a zero coordinate. This includes every corner of a plaquette crossing a cut, and costs at most $C N^3(1+\log\beta+D)$ for the fixed partition. All other constraints follow from the corner inequalities in their respective rectangles. The center, comass, and normalization bounds above still hold. The maximum of three-edge sums changes by at most the sum of the six coordinate oscillations on a rectangle. On successively refined regular partitions the integrated oscillations tend to zero by Riemann integrability. Taking the partition limit after the lattice limit proves the formula.

**Signed vacuum with anisotropic Wilson couplings.** Suppose $w_{ij}$ depends only on the three spatial coordinates. At every face of orientation $ij$ replace its Wilson coefficient $\beta$ by $\beta\epsilon^{-2w_{ij}(x/N)}$. Let $Z_m(w)$ be this signed thermal partition, at the original mass, so that $Z_m(0)=Z_m$. Then

$$
\lim\frac{\log[Z_m(w)/Z_m]}{V\log(1/\epsilon)}
=-3\int_{[0,1]^3}\max_T\sum_{\substack{ij\in T\\\text{tree edges}}}
w_{ij}(z)\,d^3z .
$$

In the pure partition each tree factor directly costs at most $C\beta^{-3/2}\epsilon^{3w}$ by the one-face radial integral at the enhanced coefficient. The trial used for the lower bound already restricts every fundamental chord to at most $\beta^{-1/2}\epsilon^w$, so the enhanced action costs at most $3V$. Partitioning into rectangles as above proves the formula for the pure partition. At any specified spatial plane one may instead retain the original Wilson coefficient and impose the pointwise chord cap on that plane at every time. For this choice use the hard-event tree factor in the upper bound. The same trial satisfies both the cap and the enhanced-action bound. A spatial plane of identically zero weight may be left unrestricted.

The change in the spatial potential multiplies the Fock density by a bounded nonnegative gauge-invariant function of the spatial links, the same on every time slice. Each modified temporal Wilson convolution has a positive kernel in the operator sense. Its single-link class function is a positive constant times $\exp[(\beta\epsilon^{-2w}/2)\operatorname{tr}_{\bf2} U]$. Expanding the exponential in powers of the fundamental character gives nonnegative multiplicities and coefficients in its character expansion for each finite coupling. Tensor products give the positive convolution on all spatial links, and it commutes with the local gauge action. In the gauge-invariant transfer take the sandwich by the square root of this convolution. The two bounding Fock mass factors from $1\le B_0\le7$ are independent of every gauge coefficient and of the bounded nonnegative spatial multiplier. The eigenvalue comparison with a fixed positive mass followed by the thermal trace, together with the pointwise positive-mass determinant bounds, yields

$$
e^{-CV} Z_{\rm g}(w)\le Z_m(w)\le e^{CV} Z_{\rm g}(w),
\qquad |m|\le1/2592 ,
$$

where $Z_{\rm g}(w)$ is the pure partition with precisely the same replacements. The constant is uniform even for unbounded coupling ratios and spatial hard indicators. Applying this estimate also at $w=0$ proves the signed law. In particular for hard constraints on the three spatial planes alone, imposed on every time slice, the integrated Pfaffian with its physical sign has the same logarithmic rate as its absolute value. The original whole-torus complement-tensor argument gave absolute sizes for general hard spacetime constraints. [Canonical transfer mass comparison](../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) · [Finite signed and positive-mass partition bounds](../wilson/signed_window/physical_pfaffian_mass_pressure.md)
