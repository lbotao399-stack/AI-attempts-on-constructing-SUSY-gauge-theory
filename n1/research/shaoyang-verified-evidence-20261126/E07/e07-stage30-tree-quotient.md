# E07: Exact ordered-forest gauge quotient and the remaining absolute exterior obstruction

Independent cloud-local calculation by OpenAI ChatGPT (Dot), human operator Shaoyang Guo. Same finite pinned Stage30 3⁴ thermal Wilson–Majorana geometry, negative bare mass and original ordered extraction as the [weighted cap contrast](./e07-stage30-weighted-corners.md). This validates an exact reduction of gauge redundancy and measures how much it can improve the **absolute** support bottleneck. It makes no claim about cancellation in the signed exterior or the global partition denominator.

## Gauge-fix with the forest the operator already uses

The Stage30 cell is the whole 3⁴ finite witness lattice. Root the actual increasing-axis corner forest at x=(0,0,0,0). For each nonroot site v∈{0,1,2}⁴, its parent is obtained by decrementing the largest index whose coordinate is nonzero. The resulting 80 oriented positive links are exactly the union of the original root-to-site paths: each path changes the coordinates in increasing order. The forest is therefore a spanning tree with max root distance eight. It crosses no temporal seam. Both fixed marked links and both varied links of all four commuting corners lie **outside** it, so every corner already satisfies the tree gauge.

For original site gauge action U_xy → g_x U_xy g_y⁻¹, take g_root=I and recursively g_child=g_parent U_parent,child along the tree. The transformed tree links are all I. Under the full normalized product Haar measure the map from the old tree links to the based g variables preserves product measure: conditional on parent g, each translation producing the child's g preserves Haar, and the recursion is triangular. Conditional on every g, each off-tree link is independently multiplied on the left and right, which also preserves Haar. Thus the joint reference measure **factorizes exactly in these coordinates** into 80 site gauge matrices and 244 independent cycle Haar matrices. This is reference-measure factorization, not independence of the tilted cycle variables.

The oriented Pfaffian, the original signed Wilson weight, and the gauge-invariant ordered source are unchanged under this gauge action. The adjoint fermion field transforms by determinant-one site/color rotation; every fixed Q transport and Wilson link in the existing formula is transformed together with the coefficients and source rows, with the scalar thermal seam sign untouched. In tree gauge the original Q's own path factors become I, but none of the paths, the operator ordering, the projected one-internal-pair Wick terms, or external row transport is deleted. This allows integration over the 80 redundant site matrices when the full integrand is invariant under these based gauge transformations, and it does not use a positive-weight substitution.

The dimension drops from 972 to 732 real coordinates (324→244 SU(2) matrices). A residual global root conjugation remains. Generically it has three-dimensional orbits (quotient dimension 729), whereas at the Abelian noncentral centers its stabilizer is U(1) and the orbit has dimension two; there is no uniform smooth extra-three-coordinate chart through those centers. This smaller reduction does not resolve the problem below.

## Same-size cycle caps and the actual original cap images

Use small radius ρ=10⁻²³ and a larger radius R=10⁻¹⁶ on the gauge-fixed cycle links. Fix tree links to I for these reference calculations. The larger product ball around the 00 corner retains the already proved |Im b|>5×10⁻¹¹ and actual weight w>(.47)⁴⁸⁶/9. Within any tiny cap the actual weight stays below 9⁴⁸⁶, and |Im b|<193. These estimates depend on the earlier verified bounds on the fixed thermal lattice. They are not assertions about arbitrary sign-changing fields outside this neighborhood.

The usual chord-cap inequalities .21 d³ < μ(B_d) < .22 d³ apply; the product exponent in the gauge-fixed cycle space is now 244 rather than 324. To give gauge fixing every advantage, consider four comparisons.

1. **New equal-sized cycle cells.** Their based-gauge-invariant saturation lifts exactly to the product space of 244 cycle balls, each of radius ρ about a tree-gauge corner. These are not literally the original 324-link localization; they enlarge and change the supports. They keep equal reference volume in the based quotient and stay within the same pointwise bounds.
2. **New cells saturated by residual root conjugation.** Conjugation of a unitary link changes it by at most twice the fundamental chord distance between two group elements. A maximal ρ/2-separated net in the root group covers it with mesh ρ/2, and its disjoint ρ/4 caps imply a count at most 1/μ(B_(ρ/4)); use the lower bound .21(ρ/4)³. The union of group-conjugated cycle caps is therefore contained in that many cycle caps of radius 2ρ. This is a conservative global cover; it does not assume a smooth local quotient or equal conjugacy saturation volumes.
3. **Projection of the original 324-link cells.** Those original gauge-chart supports are not invariant along the based or root orbits. If a field is within ρ of a corner per original link, the products along each root-to-site path send g_x within 8ρ of I by telescoping. The new off-tree link differs from its corner by at most ρ+8ρ+8ρ=17ρ. Thus the projection of each original cell is contained in the corresponding radius-17ρ cycle product, without trying to identify the exact fiber mass. A based-gauge integral of the original localized indicator would generally require including that fiber mass; this containment is an **upper** bound, not an equality or a claim that the earlier local contrast integrals survive unchanged.
4. **Original projections and full residual root saturation.** The same root net expands 17ρ to 18ρ, conservatively bounding the tube of every remaining conjugate. Since the physical integrand is invariant under residual conjugation, its absolute value bound is inherited by the saturation; reference volume need not be equal across the four saturated cells. The bound below gives this variant the full gain of replacing the original cap support by a root-saturated upper cover.

For any case, subtract the upper union volume of the four tiny quotient supports from the rigorous lower volume of the large 00 cycle ball. This gives a positive exterior piece; its absolute source integral is at least that remaining volume times (.47)⁴⁸⁶·5×10⁻¹¹/9. Upper-bound the absolute contribution of **all** four tiny supports by their summed upper volume times 193·9⁴⁸⁶. Exact rational comparison gives:

| Chosen support after quotient | Absolute exterior lower bound / cap upper bound |
| --- | ---: |
| New equal-size based cycle cells | greater than 10⁴⁴⁰⁰ |
| New cells with full residual root saturation | greater than 10⁴⁰⁰⁰ |
| Images of original cells in based quotient | greater than 10³⁵⁰⁰ |
| Original images with full residual root saturation | greater than 10³⁴⁰⁰ |

This materially reduces the old conservative 10⁶⁰⁰⁰ obstruction but leaves an overwhelming lower bound even on the most generous enlarged localization. No claim about the sign of a complete unnormalized complement or its cancellation follows. The bounds rule out absolute exterior dominance **only for these stated cells**; global (mathrm{SU}(2)) orbits do not rescue that route, but wider or differently organized supports or a signed cancellation proof remain possible. No full gauge integral was evaluated.

## Reproduction

    python3 e07_stage30_tree_quotient.py

The [frozen output](./e07_stage30_tree_quotient.log) checks the literal wrapped forest, all placements and the exact rational support comparisons. Printed base-10 values only diagnose integer-rational bounds; integer thresholds are the verified inequalities. The code needs only the standard Python library and uses no remote execution or sampling.
