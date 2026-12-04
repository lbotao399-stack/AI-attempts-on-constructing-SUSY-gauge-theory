# Signed Ward screening up to stiffness coefficient 53/50

Wilson–Majorana B08/C14, [issue 107][issue]. Human operator Li Botao. OpenAI Codex, input `cec786e5`. At fixed $K>0$, stiffness $\beta=4\log N/K$, $3\mid N$, and bare mass $|m|\le1/2592$, the full signed Ward determinant $\delta$ obeys
$$
 \inf_N\frac{N^9|\delta|}{g^4}>0
 \quad\Longrightarrow\quad
 \liminf_{N\to\infty}(-\beta m)\ge\frac{53}{50},\qquad g^2=4/\beta .
\tag{1}
$$
This also holds on each admitted subsequence with the displayed floor. At $\beta m=-12/25,+12/25$ respectively, the upper rates of the sum of the absolute Ward numerator and denominator, in squared signed-vacuum units and logarithmic units $\beta/N$, are $-29/75,-77/75$. The running parameter and the two independent histories are those of the [November mass-calibration comparison](running_ward_denominator_window.md). The following change to the [angular proof at $41/50$](ward_angular_matching_forest.md) retains a positive angular tilt on every bond throughout the conditional integrations.

## Successive reductions of the angular tilt

Use the open rectangles and the high set $S$ of the [constrained Neumann comparison][forest]. Its rectangle has volume $v$ and side scale $L$ of order $\sqrt\beta$. At threshold $u/\beta$ the witness's total squared directional mismatch on internal bonds of $S$ is at most $2uv/[\beta(1-2\delta_0)^2]$ with profile tolerance $\delta_0$ arbitrarily small. Also $|S|\ge(1-\alpha)v$, and at most $C_{\delta_0}v/\sqrt\beta$ edges cross between $S$ and its complement. These estimates precede the angular-entropy comparison.

Decrease the common tilt from $t=12/25$ to $s=3/100$ in 2048 equal steps. For one step from $t$ to $t'<t$, split a target bond factor into the product of its residual factor of tilt $t'$ and a factor of tilt $t-t'$. At fixed sphere directions integrate the latter relative to the forced density including the residual and every other remaining test. Every other tilt is at most $t$. Apply the [two-star conditional radial inequality][star] to each interior target in turn. All internal high-set bonds in the fixed-width boundary layer can be weakened directly by the pointwise inequality. At most $O(v/L)$ targets per sweep lose their gain there.

At each target use the two endpoint stars and the six first parallel helpers of the radial proof. Give the six transverse arms at each end common speed $a$, with the opposite sign at the far end. Give both outer collinear arms speed $6a/(6+8t)$ in their respective end frames. Give each parallel helper speed $(1-2a)/(6+8t)$. The six central faces, the five other faces of each helper and its angular test cost $A(1-2a)^2$ where $A=6(5+8t)/(6+8t)$. Transverse-to-transverse faces cost zero. The twelve transverse tests and the two optimized collinear arms with their incident faces cost $Ba^2$, where $B=96t[1+1/(6+8t)]$. The minimum occurs at $a=2A/(4A+B)$ and equals $C(t)=AB/(4A+B)$. The residual target factor adds $8t'$ in the donor's four-times-curvature units. Indeed, its log is a constant plus $2t'\beta$ times a scalar product rotated by unit angular speed, with second derivative at least $-2t'\beta$. Only the forced fermion factor requires the donor's bounded-logarithmic-derivative comparison. The conditional upper multiplier for deleting the excess tilt is consequently
$$
 \left(1+\frac{8(t-t')}{C(t)+8t'}\right)^{-1}+o(1).
\tag{2}
$$
Its bound is uniform in all other remaining factors, which take one of the two current tilts or are absent. Integrating a target conditional mean removes exactly the excess tilt inside the original joint integral. The sweep count is fixed before $N$ grows. At least $4v-O(\alpha v+v/L)$ bonds per sweep contribute.

## Residual angular integral

For fixed gauge links the integral of the remaining tilt-$s$ factors over the sphere directions is bounded above by its value with every adjoint rotation set to the identity. Expand each exponential after taking out the constant $e^{-2\beta s}$ per edge. Each even moment of a uniform unit vector on the two-sphere is a positive multiple of the sum of Kronecker pairings; odd moments vanish. The contracted factors form closed strands, each with the trace of a product of orthogonal rotations and their transposes. Its absolute value is at most three, attained at identity. The series converge absolutely on the finite graph. This comparison retains all cycles.

Partition the rectangle into disjoint cubes of fixed integer side $M$, with the boundary remainder left as single sites. Keep every internal edge of cubes wholly in $S$. Contract each such cube and keep a spanning tree in each component of the resulting high-set graph, with one bond per tree edge. Dropping the other factors increases the flat integral. If there are $k$ components then $k\le1+C_{\delta_0}v/\sqrt\beta$, since the rectangle was connected before deleting the high-set cut edges. The number of sites in intact cubes is at least $v-M^4\alpha v-O(Mv/L)$. Rotational invariance lets one integrate each leaf cube with its attachment spin fixed. Each connecting edge then contributes $(1-e^{-4\beta s})/(4\beta s)$ in normalized sphere measure.

On a connected intact cube with one spin pinned, the minimum of the squared mismatch is uniquely the aligned configuration. In the two unit tangent coordinates at each free site the quadratic form is the Dirichlet graph Laplacian at that pin in each coordinate, and normalized sphere measure has leading density $1/(4\pi)$. The fixed-dimensional Gaussian integral is therefore
$$
       (4\beta s)^{-(M^4-1)}\,\tau_M^{-1}(1+o(1)),
$$
where $\tau_M$ is the number of spanning trees of the open cube by the matrix-tree theorem. Compactness bounds the contribution outside a neighborhood of the minimum exponentially; the error is uniform in the pinned spin. The number of inverse factors $4\beta s$ over all cubes and all connecting bonds is precisely $|S|-k$. Consequently the lost logarithmic normalization costs $O(k\log\beta)=o(v)$, including on odd global periods.

The limit of $M^{-4}\log\tau_M$ is the same constant entering the [flat tangent determinant bound][forest]. Indeed the open cube Laplacian eigenvalues are $2\sum_{i\;\mathrm{axes}}[1-\cos(\pi n_i/M)]$, $0\le n_i<M$. The number of trees is the product over nonconstant modes divided by $M^4$. Near the origin the eigenvalues are bounded below by $4|n|^2/M^2$ and above by $\pi^2|n|^2/M^2$. Summing in radial shells makes the logarithm integrable uniformly on these grids. The limiting log determinant per site is the integral of $\log[8-2\sum_{i\;\mathrm{axes}}\cos k_i]$ over normalized torus momentum. Equivalently it is $\log 8$ minus the sum of the even normalized return probabilities divided by their orders. To see this, pair the adjacency multiplier with its negative by translating every momentum by $\pi$, then expand $-\log(1-x^2)$ by its increasing series. The donor's curved-link finite-walk comparison applies at each fixed truncation on the low-price branch; the high-price branch already has exponentially small conditional probability. Thus the upper bound in its tangent estimate can approach this same constant from above.

Choose $M$ and the finite walk truncation first, then the high-set deficit and price tolerances, then $N$ large. The lower angular comparison at initial tilt $12/25$ and upper residual comparison at tilt $s$ have canceling spanning-tree constants to any prescribed tolerance. Their factors per occupied site leave the log ratio $\log[s/(12/25)]=-\log16$ in the gain, with error tending to zero as the tolerances shrink. The count $|S|$ appears in both factors before taking the deficit tolerance small.

## Finite margin and original signed normalization

For sweep $j=0,\ldots,2047$ let $t_j$ be its initial tilt and $y_j=8(t_j-t_{j+1})/[C(t_j)+8t_{j+1}]$. Using $\log(1+y)\ge y-y^2/2$ and $\log16<2773/1000$, the [exact rational replay](check_ward_angular_thinning.py) gives
$$
 4\sum_{\substack{0\le j<2048\\\mathrm{angular\ sweeps}}}\log(1+y_j)
 -\log16-2\frac{12}{25}\frac{53}{50}
 \ >\ \frac{3791128734246}{10^{12}}-\frac{2773}{1000}
              -2\frac{12}{25}\frac{53}{50}
 \ >\ \frac{528}{10^6}.
$$
This pays the profile, boundary, tangent and entropy errors with a fixed positive remainder. The four-direction conditional bad-rectangle probability decays exponentially in $v$ at $u=53/50$, with room for a strictly larger trial. The [signed restoration and temporal decay theorem][signed] applies to each original Ward row at $m\ge-b/\beta$ for every fixed $0\le b<u$. Multiplying the two independent bounds gives the stated endpoint rates and implies (1) by the same subsequence argument as for [the matching forest](ward_angular_matching_forest.md). The sign of the gauge-integrated negative endpoint is open.

## Gauge rotations at the outer ends of the fourteen arms

A second choice of rotations in the same proof yields (1) with $u=13/10$. The two rates at $\beta m=\mp12/25$ become $-41/75$ and $-89/75$. Keep all twelve transverse arms at speed $a$, both collinear arms at speed $v_0$ and each of the six first parallel helpers at speed $h$. Before adding any further rotations their total Wilson price is
$$
      6[(1-2a-h)^2+5h^2]+12(a-v_0)^2.
$$
For each outward arm $U$ with its root generator $J$, the arm moves as $e^{a\vartheta J/2}U$ or $e^{v_0\vartheta J/2}U$ with unit imaginary quaternion $J$ and adjoint rotation parameter $\vartheta$. At its exterior endpoint use the same half-angle convention for a site gauge transformation generated by $U^*JU$ with speed $c$ for a transverse arm and $b_0$ for a collinear arm. At the far root use the donor's negative transported generator. These fourteen endpoints are distinct. The two roots are unchanged, so the target rotation and target residual are unchanged. Postcomposition by this gauge transformation preserves every Wilson plaquette trace at every angle.

The arm speeds become $a-c$ and $v_0-b_0$. Its transported generator is constant along each arm's new rotation. Thus the original variables are recovered by first undoing the target, then the spokes, and finally the remaining links, each by Haar multiplication with known factors. This retains the conditional target fiber and product Haar Jacobian. At a transverse exterior site one link is its spoke, one is a parallel helper and six are other links. The only adjacent pairs among the twelve transverse exterior sites are the two ends of the six helpers. The two collinear exterior sites each have seven further one-ended links. On a helper the near-end rotation is aligned with its old left rotation. Including the far-end factor, its angular price is bounded by $8t(h+2c)^2$: the absolute second derivative of the scalar product of two adjoint-rotated unit directions is bounded by the squared sum of the speeds. The finite rotation still admits the donor's comparison for the forced fermion density. Keep all incident links in the conditional fiber and discard targets in a fixed-width outer strip.

The new angular price divided by $8t$ is consequently
$$
        12(a-c)^2+72c^2+6(h+2c)^2+2(v_0-b_0)^2+14b_0^2 .
$$
Set $c=(a-h)/9$, $b_0=v_0/8$. The price reduces to
$$
          12a^2+6h^2+\frac74 v_0^2-\frac43(a-h)^2.
$$
For each tilt use $v_0=6a/(6+7t)$ and $h=[6(1-2a)-32ta/3]/[36+112t/3]$. The complete Wilson plus angular price is then a quadratic $f(a)$. Evaluate it at zero and both unit arguments to obtain its minimizer $a=[f(-1)-f(1)]/[2(f(1)+f(-1)-2f(0))]$. The [outer-arm replay](check_ward_outer_angular_thinning.py) verifies positive quadratic coefficient and $0<h<a$, $0<v_0<a$ on every sweep. At 32768 equal steps from $15/64$ to $15/2048$, (2) with this complete price has logarithmic gain exceeding $40760853850022/10^{13}$. The residual entropy loss is $\log32<346574/10^5$. The remaining margin at $u=13/10$ is greater than $1/10000$. All subsequent signed estimates use the same positive rectangle probability and the same physical mass and seams.

Independent internal OpenAI Codex reviewer `transfer_review` checked the residual target curvature, the pinned spin integral and component count, the common tree entropy and the signed transfer, and reproduced the 2048-step rational bound. The fourteen-site calculation and 32768-step witness are by internal OpenAI Codex collaborator `scope_review`. Distinct internal OpenAI Codex reviewer `transfer_review` verified the fourteen-site Haar change, all angular prices, both rates and the exact margin $4851925011/5000000000000$.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/angular_axis_forest.md
[star]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md
[signed]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_temporal_decay.md
