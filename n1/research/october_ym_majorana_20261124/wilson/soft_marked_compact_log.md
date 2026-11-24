# The moving compact soft partition in the full first-block source norm

Fix the Wilson–Majorana first block, $|m|\le1/2592$, and a real coarse center obeying (3) of the [local staircase construction](../../stage40_locality_20261124/background/zero_centered_compact_support.md). Use its zero-centered variables $u=gT_N\phi$, its actual Haar factors, its $e^{3b|X|}$ elementary norm and the complete source radii $2,r_\eta$ of its (22). For any prescribed finite mark radius $T>1$ we prove a positive weak-coupling interval with an analytic connected bound uniform in volume. All real centers in the stated coupled domain are covered.

Let $w_x^{\rm bad}$ be the [analytic chord weight, (1)–(4)](../../stage40_locality_20261124/background/analytic_soft_partition.md), evaluated at the *moving* coarse link and the original fine configuration. Denote its soft threshold by $R$ to distinguish it from the hard fluctuation radius $r$. Keep $k=\lfloor t_0R^2/2\rfloor$. Write the exact conditional compact partition, including every original and retained Grassmann generator, with one factor $1+z_x w_x^{\rm bad}$ per cell. The independent commuting marks $z_x$ have radius $T$. At $z=0$ this is the full physical first-block density, and at $z_x=-1$ for all $x$ every soft good factor is inserted.

Keep the coordinate map, principal hard domain, and hard good indicators fixed at the real center. The changed coarse link enters the physical density by its [exact 81-path kernel ratio, (2)](../../stage40_followup_20261124/extraction/original_variable_coarse_response.md). This ratio includes every fine configuration and the kernel denominator cancels between numerator and reference. Use a common coarse-coordinate radius at most half the soft weight's outer Cauchy radius (12). Shrink it further so the kernel-ratio rooted budget is at most $b/8$, as in (3)–(6) of that source with the finite zero-centered support sizes. This radius depends on $g$ and stays positive independently of volume.

For each cell $x$, let $S_x$ contain every fluctuating variable, orbit variable, coarse link and endpoint needed by its 244 chords in these coordinates. Use a cell ball large enough to contain them; the center and $T_N$ have the finite background supports of the staircase construction. Denote by $v$ a common bound both on $|S_x|$ and the number of these translated balls containing one cell. Enlarge the hard-collar radius $D_N$ once so that if $y\in S_x$, the whole of $S_x$ belongs to the collar ball about $y$. Recompute $n_N,\Delta_N$ and $b=b_N$ with this enlarged $D_N$ before applying (18). All these geometric bounds grow at most polynomially in the fixed whitening degree $N$.

At half the outer Cauchy radius the twelve Taylor coordinates entering one chord sum cost $2^{12}$. The global bound (4) on its complex exponential and (14) on its bad weight give

$$
\|w_x^{\rm bad}\|\le 2^{12}(1+e),\qquad
\|w_x^{\rm bad}\|\,\mathbf1_{S_x\ {\rm all\ good}}
 \le 2^{12}e\left(\frac{61B_T^2r^2+1/(2t_0)}{R^2}\right)^k.
$$

Indeed on this good set each three-component fine coordinate has $|u_e|\le gB_T r$, by the matrix block row bound. The squared chord is at most $|u_e|^2/4$, and $244/4=61$. This estimate also holds when all the other coarse Taylor marks are present at their small positive radius: the twelve local coarse coordinates are the explicit arguments of the moving chord weight and the integration coordinates are frozen.

**Exact grouping.** For an exact set of hard bad centers, use its [overlap components $B$ and disjoint collars $\Gamma_B$, (6)–(8)](../../stage40_followup_20261124/quartic/one_copy_bad_block_bound.md). Put the entire factor $1+z_x w_x^{\rm bad}$ in the measure of $B$ whenever $S_x$ meets $B$. The enlarged collar rule makes this assignment unique. A support meeting two distinct components would force their balls to overlap. As a weak factor on the whole integral insert

$$
1+z_x w_x^{\rm bad}\prod_{y\in S_x}\mathbf1_{|\phi_y|\le r}.
$$

When a bad center meets $S_x$ this weak factor equals one and the collar contains the physical factor. Otherwise the weak factor equals the physical factor and no collar contains it. Their product is the requested integrand on every hard-label configuration. This uses only the idempotence of the original hard labels. The external Haar, Pfaffian, Gaussian and source-contact normalizations are common and kept.

At most $v|B|$ soft factors enter one collar. Its complete decorated measure in the Taylor–Grassmann norm therefore costs at most the original bound (17) of the staircase theorem multiplied by

$$
\exp\!\left(v|B|\log[1+2^{12}(1+e)T]\right).
$$

Add $v\log[1+2^{12}(1+e)T]$ inside the square brackets of that theorem's radius formula (18), and use the enlarged collar counts. Its proof of a rooted bad-measure budget $b/8$ then applies verbatim. At fixed $T$ the added cost is polynomial in $N$. The exponentially decreasing whitening residual and the long-atom bound therefore still permit a finite $N$ in the ordered choice (18)–(22); $r$ is fixed at that choice before restricting $g$. Choose $R$ large enough that

$$
R^2\ge 4[61B_T^2r^2+1/(2t_0)],\qquad
v e^{3bv}T\,2^{12}e\,4^{-\lfloor t_0R^2/2\rfloor}\le b/8,
\qquad t_0R^2\ge2.
$$

This bounds all weak soft factors together by $b/8$. The hard bad measures and inherited weak terms cost $b/8$ each; physical kernel ratios cost $b/8$. Thus the total is at most $b/2$. The two tree inductions (9)–(10) in the [connected logarithm theorem](../../stage40_followup_20261124/extraction/one_copy_connected_logarithm.md) allow total elementary norm up to $b$. They give, for the relative logarithm with the original scalar and retained Gaussian prefactors kept outside,

$$
\sup_y\sum_{P\ni y}e^{b|P|}
 \| (\log\Xi(z))_P\|_{\rm coarse;\,2,\,r_\eta;\,T}\le b/2.
$$

The norm sums **all** soft-mark degrees, including repeated powers in the logarithm. Every mark in an atom is carried by its weak support or its assigned collar. For distinct cells $x_1,\ldots,x_j$ the coefficient of $z_{x_1}\cdots z_{x_j}$ is the connected insertion of the actual moving soft weights in the moving normalized compact measure with all physical sources. For the minimum size $\ell$ of a connected cell set containing those centers it obeys

$$
\left\|[z_{x_1}\cdots z_{x_j}]\log\Xi(z)\right\|_{\rm coarse;\,2,\,r_\eta}
\le (b/2)T^{-j}e^{-b\ell}.
$$

The normalization here divides by the unmarked partition as a coefficient-algebra element. In the mixed logarithmic coefficient that division cancels exactly. At $z_x=-1$ the complete nonconstant-in-marks part obeys

$$
\|\log\Xi(0)-\log\Xi(-1)\|_{b,\rm root;\,coarse;\,2,\,r_\eta}
\le b/(2T).
$$

Indeed a nonconstant marked monomial costs $T$ or more in the joint norm. Both compact integrals use the same hard integration domain, and their common external log factors cancel in this difference. The result includes the scalar and every retained/original-source coefficient at fixed per-generator radii. It concerns the chosen first-step input on $\delta\le g^2$. The germ of an individual atom is computed at a frozen real center; identifying intrinsic local analytic atoms across centers and proving stability of the actual next interacting input are separate estimates.
