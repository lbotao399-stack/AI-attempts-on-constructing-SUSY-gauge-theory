# Joint parameter budget and the intrinsic extraction norm

Wilson–Majorana, first physical averaged block. Use the compact map, scalar stability and good expansions of [map.md](map.md), [stability.md](stability.md) and [good.md](good.md), with the retained Grassmann radius two. The estimates below apply to the local staircase on its coupled domain. On the fixed curvature rectangle they use the additional local-center estimates: base support radius $R_v\le C_v(1+\log(1/g))$, group-relative gauge Hessian gap and fixed fluctuation range, complete residual group-force bound $Fg^2$, uniform local small-chart derivatives, and (5) of the stability note. The constants for the local complex coarse tube of the shifted center may depend on $g$. All radii and majorants below are independent of the volume.

## Geometry and cutoff order

Fix $p$ and the compact-map constants, including $L$ for its real bi-Lipschitz bound, and $a_*=c/(2L^2)$. Let $a>0$ be the original compact Pfaffian/source support exponent, $s>0$ its fine-link coordinate radius, and $J+J_\chi,J_\eta$ its complete scalar/retained and original-source norms at the original source radii. Use
$$
 T=1+\log(1/g),\qquad N=\lceil T\rceil,qquad L_0=N+162,qquad K=N
 \quad(0<g\le e^{-1}).
$$
Here $L_0$ cuts off the size of the native compact scalar/source supports and $K$ cuts off the length of the Jacobian walks. They are independent operations. The choice above permits a short power-counting proof without optimizing their rates.

Let $R$ be a positive integer bounding every row's group-map input and base-dependence radius and also both corresponding radii of each complete residual coefficient, with $R\le C(1+pN+R_v)$. Enlarge it by the fixed original stencil radius. Take $v$ to bound both the size of this cell ball and the inverse number of its possible cell roots; the $81$ possible fine sites and $244$ nonforest links per cell will be counted separately. A ball of cardinality $(2R+1)^4$ suffices in the periodic maximum-cell metric after enlarging $R$ for the fixed conversions. A length-$K$ cycle may join $K$ such neighborhoods along consecutive roots. Let
$$
 D=4(K+2)R+2L_0+8,\quad n=(2D+1)^4,\quad \Delta=(4D+1)^4,\qquad
 b=\min\{1/64,\,1/(64n),\,a/(64v),\,(\log2)/(6v)\}.
$$
These collars include fluctuation variables, orbit matrices, all original/retained endpoints and every coarse base argument. Within-cell multiplicities stay present. The actual spatial weight below is $e^{3b|X|}$, with the **entire** connected set $X$. A support root in a Jacobian walk need not be a walk vertex; charging one of its balls costs at most $244v$ choices. The $k$ choices of cyclic position cancel the trace-log $1/k$. Distinct labels with identical support are counted separately.

Use $C_N=244v$ in the rough rank and real localization estimates. One may take $K_N=324v(J_\chi+1)$ for bad short retained decorations, allowing a factor two for varying coarse coefficients (after decreasing the coarse radius). Define the good-cell cutoff by
$$
 r^2=2928+\frac{2}{a_*}\left\{K_N+
 n\left[\log2+3+6C_N\log L+366\log(1/a_*)+3b\right]
 +\log\left(2\Delta^2+32n/b\right)\right\}.                         \tag{1}
$$
This uses $\epsilon_{\rm s}+\epsilon_{\rm l}\le1$ in the omitted real/complex potentials. The Gaussian factor is the integral of all 732 coordinates, including the original $(2\pi)^{-366}$ normalization. With (1) the rooted bad-block activity is at most $b/16$ at exponent $3b$: its geometric-series ratio is at most $1/(2\Delta^2)$ and at most $b/(32n)$, so the usual $n$-root count and geometric denominator at most two give $b/16$. The negative constant in the real stability estimate costs at most one per collar cell once $3C_N(F+124416)^2g^2/(2c)\le1$, incorporating the bounded derivative of the change of center in $F$ if required.

With these choices $R,v,D,n,\Delta,b^{-1},K_N,r^2$ are bounded respectively by constants times
$$
 T,\quad T^4,\quad T^2,\quad T^8,\quad T^8,\quad T^8,\quad T^4,
 \quad T^{12}.                                                     \tag{2}
$$
The logarithm in (1) is absorbed by that last displayed power for $T\ge2$. These bounds use the fixed positive lower Hessian bound and fixed $p$, not a volume-dependent approximation of the map.

## Independent analytic radii and six weak budgets

Choose first a positive *outer* coarse tube valid at the actual finite-depth shifted reconstruction, group map and local gauge derivatives, on the given coupling and real domain. The coarse coefficient radius $\rho>0$ can be reduced after fixing $N,g$ by the following tests. First apply multivariable Cauchy on each local ball with $M$ coarse coordinates, at ratio at most $1/(4M)$ of its outer radius. This costs at most two on the complete coefficient norm. Keep a separate positive fine good-ray disk $|z|\le c_0/r$ in the local small-field composition, where the physical $g$ in every normalized kernel stays fixed. Only the input fluctuation is multiplied by $z$. The outer real fine-coordinate radius of these local good gauges stays fixed by their uniform small-chart derivatives. One can use half their available tube for this ray and shrink only the coarse radius further, even when the shifted reconstruction has a much smaller coarse tube. Applying a single common radius to *both* variables before Cauchy would unnecessarily introduce its inverse cubed into the remainder divided by $g^2$.

Further decrease $\rho$ for the following finite conditions. The complete force bound is at most $2Fg^2$, the compact-coordinate substitution fits $s$, and the residual's nonconstant coarse part is at most its uniform real envelope upper bound. At arbitrary real input $W$, require $2D_N(g,\rho)\le1$ in (3) of the stability proof, so the complete nonconstant coarse norm costs at most one per collar cell. The exact normalized Haar denominator ratio there requires $t[(1+d(\rho))^{19}-1]<\log2$. Every left side tends to its real or zero value on decreasing $\rho$, uniformly over the compact real centers, using the finite neighborhood and the positive outer tubes at the fixed $g,N$. The cell count and the 732-dimensional rough-radius selection (1) do not use $\rho^{-1}$. A separate *original Grassmann source* radius reduction is specified below. A small coarse analytic radius cannot make a degree-zero original-source contact small.

Allocate to each of the following six *log-potential* families at most $b/128$ in the rooted weight $e^{3b|X|}$:

1. All short nonlinear good gauge remainders, the summed linear force and its group-Hessian correction, short compact scalar/retained differences, input Haar and short Jacobian differences together. By (2) of the good proof and its actual root counts the sum is at most $C v g(r^3+r+g r^2)$ using the independent good-ray radius. The original fine compact rooted norm may be used before the support enlargement since $3bv\le a/2$. Each short support fits the counted collar and $3bn\le1$. In a formulation estimating good Jacobian differences by the simultaneous fine Taylor radius of map.md one instead obtains an extra polynomial factor $M=O(v)$ on that term, which yields the same parameter choice.
2. The residual quadratic, with each pair coefficient's full connected base-support ball. Its bound is $C v r^2(N+1)^d q^N$ by the spectral-tail envelope, after a harmless fixed enlargement of $d$. Use the finite-range spectrum proof at the shifted group-relative Hessian rather than substituting the original staircase Hessian.
3. All long compact scalar and retained differences, with a bound $324 v (J+J_\chi)e^{-aL_0/2}$. Real and complex configurations are evaluated in the original compact fine-link tube. The same-$V$ central subtraction costs the factor two, and the displayed constant allows an additional factor two.
4. The long group-Jacobian differences, bounded by $1464 p v(2\theta)^{K+1}/(1-2\theta)$ using the entrywise estimate $\theta<1/8$ in map.md.
5. All terms containing an original source. Starting at the supplied positive original-source radii, multiply each by
$$
 \zeta=\min\{1,\,b/[20736v(J_\eta+1)]\}.
$$
Each such monomial contains at least one original source. The transformed rooted cost is at most $162v\zeta J_\eta\le b/128$. This includes the orbit-dependent central original sources, and leaves retained radius two.
6. If the previously accepted bare input is perturbed by a complete compact source interaction, its original scalar-inclusive norm must be at most $b/(20736v)$ for this budget. The actual bare Wilson term uses zero in this optional slot.

All short and tail weak budgets 1–4 hold simultaneously on some $0<g\le g_0$: the first is bounded by $g$ times a fixed polynomial in $T$, the others by fixed polynomials times $q^N$, $e^{-aL_0/2}$ or $(2\theta)^K$. By (2), each divided by $b$ tends to zero. The good-input restriction $g r\le c_0/2$ and the real stability restriction also hold there. If a particular physical source radius was already reduced for this coupling, use the smaller of the two positive bounds; never apply both reductions to the physical sources themselves. Changing the **norm** leaves their coefficients unchanged.

For every potential $A$, $\|e^A-1\|\le\|A\|e^{\|A\|}\le2\|A\|$ in this range. The elementary weak cost is at most $12b/128=3b/32$; the omitted scalar cost assumed in (1) is less than one. Adding the integrated bad activity gives a total at most $5b/32<b/4$. The two tree estimates in the actual one-copy logarithm consume one $b|Y|$ each through the bound on the sum of overlapping labels, giving the polymer-activity bound at $2b$ and the exact logarithm bound at $b$. The overlap graph is a tree on elementary labels in the majorant. Its edge count alone does not pay a lattice ball's cardinality. On the discrete connected support a nearest-neighbor spanning tree through *all its cells* has $|Y|-1$ edges; a tree through only marked endpoints does not give this estimate.

## Complete reference and C13 extraction

The relative bound $5b/32$ must be added to a separate bound on the entire external reference. With $c_{\rm site}(g,r)$ the logarithm of the actual constant per coarse site, its cost is $e^b|c_{\rm site}(g,r)|$. Include the exact normalized kernel constants, the powers of $g$, the Gaussian/Haar coordinate constants, the original normalized Berezin factor, and $\log p_r$ with the actual multiplicities. Count the classical action at the chosen center with **all** its Wilson plaquette and gauge-normalizer local functions: the sum before division by $g^2$ at a real site is bounded, since at real compact inputs the Wilson word has absolute trace at most two and the original denominator lies between $e^{-t}$ and $e^t$. Its complete coarse norm has a finite bound at this same $\rho$ by the ratio estimate. The rooted classical cost is at most $C v(1+1/g^2)e^{3bn}$. The external complete fine Pfaffian logarithm and source-independent-in-orbit retained quadratic at the center cost at most $162v(J+J_\chi)$. The exact central group Jacobian costs at most $732pv(2\theta)/(1-2\theta)$, using all lengths; it is $p\operatorname{Tr}\log(I+A_N)$. Each bound uses the actual base-dependence neighborhood. Orbit-dependent central $\eta$ terms are in weak budget 5. Field-independent normalization constants may equivalently be kept inside the corresponding local words, with each original factor counted once. The external scalar here is the unintegrated coarse-density reference; physical partition normalization still includes the final Majorana integral.

Let $\epsilon$ be the sum of these reference bounds and $5b/32$. Provided the reconstruction, covariant hypercubic-cell translations and seam signs give the same local coefficient functions on overlaps of real-center charts, the resulting bound is precisely (1) of the [68-channel extraction](../../stage40_locality_20261124/extraction/covariant_complete_extraction.md). Constructing actual local analytic functions of the base is essential to this step. All good/bad indicators now depend only on the independent input coordinates, and the scalar subtractions at $W=I$ use the varying center itself. The coefficient algebra can therefore integrate and group these same analytic functions, with their true fixed supports, on the whole declared real domain. The extraction uses the **coarse Pauli radius** $\rho$, independently of the auxiliary good-ray radius and of the positive original-source radii $\zeta\rho_l$. In particular at $(b/2,2,\rho/2,\zeta\rho_l)$ its exact remainder is bounded by
$$
 \left[1+865e^{b/2}+17280b^{-1}e^{3b/2+3\rho/2}
             +\frac{14}{3b^2\rho^2}e^{7b/2+6\rho}\right]\epsilon .
$$
These constants are finite and common to every volume at the given coupling. This parameter selection allows $b,\rho,\zeta$ to tend to zero as $g\downarrow0$ and the displayed bound to grow. A statement requiring fixed positive exponents or source and coordinate radii across all weak couplings, or a summable repeated physical trajectory, needs an additional estimate. No comparison between different blocking depths follows from a first-step budget.
