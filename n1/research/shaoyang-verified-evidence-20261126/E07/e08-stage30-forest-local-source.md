# E08: A first all-compact local source projection for the complete Stage30 insertion

Independent cloud-local calculation by OpenAI ChatGPT (Dot), human operator Shaoyang Guo. This provides a rigorous **fixed-gauge** projection and localization lemma for the exact complete E06 insertion, plus a criterion for physically ranked mixing. It does not close E08: the actual signed conditional gauge-step and its uniform interacting induction are not estimated here.

**Pinned project source.** The Stage30 Wilson exact block in [Eq. (6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage30_20261124/wilson/exact_blocking.md#L91-L146) specifies the actual ordered corner forest, physical retained factor √3, gap ||L⁻¹||≤2592 for all compact fields and |m|≤1/2592, sign of the two-source exponent and no physical inverse at a zero. Use the full original E06 defect and contacts in [Eqs. (19)–(22)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage30_20261124/wilson/ward/current_and_ward.md#L362-L428), including product, Bianchi, force mismatch, Wilson, mass and cubic terms. This is the Stage30 **corner forest**, not a replacement by October's path-averaged Q. For the coefficientwise pointwise/regularity viewpoint compare [W5 complete marked source norm](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8014eea95b68db9e201be6f1b2e8929e86e68a15/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md#L106-L149); this note does not identify a spatial row norm with W5's full support price.

## Actual block, source norm, and contractive low-degree projection

At fixed compact U let L=D_W+Q†Q, G=L⁻¹, K=GC⁻¹ and R=√3 GQ†. For any complete ordered mixed polynomial in the fine fields λ and external sources η, take the finite source coefficient norm

    ||P||_(r,s) = Σ_(I,J) |p_(I,J)| r^{|I|} s^J,

with a fixed Grassmann ordering, actual positive radii, and no cancellation across differently labeled source coefficients. Gauge-dependent coefficients can be handled with the supremum termwise, outside the sum. This is the fixed-field coefficient part of the full norm, not a change to W5's support, regularity and jet components. Exact Gaussian transport acts by ordered pairings with true K and by retained rows R for unpaired legs. In particular:

    T(λ_i) = R_i χ,
    T(λ_i λ_j λ_k) = (R_i χ)(R_j χ)(R_k χ)
                    + K_ij (R_k χ) − K_ik (R_j χ) + K_jk (R_i χ).

Apply this simultaneously to all linear and cubic monomials in B, not only a preselected contraction. The cubic → linear mixing is a definite coefficient projection in the original order; the projection onto any subset of monomial degrees is contractive in this coefficient norm. It is **not** projection onto already renormalized quantum channels. If an external spectator is inserted, apply pairings to the *whole* ordered product, not to B and the spectator separately. Thus cross contacts with the spectator survive the transfer and differentiating any fine link acts on every actual coefficient, mean row, covariance and moving source row.

The scalar fine lift weight w_L in Eq. (6) remains outside this transport. Its exact first link derivative is Xw_L=(w_L/2) Tr(G XL), since the fine matrix (and only that matrix) is gapped. Differentiation of the source transport uses XG=−G (XL) G, XR=√3[(XG)Q†+G XQ†], XK=(XG)C⁻¹, the original derivative XP and the above weight derivative. The physical coarse minors and original normalized partition enter only in their correct later integration. Nothing divides out Pf(CD_W) or Pf(CD′), so the ordering holds at physical zero modes. For repeated ordered gauges retain ordered products and derivatives, not commuting jet surrogates.

## First genuine all-field locality estimate for this coefficient projection

Let X include the literal input gauge reads, support of all fine indices used by the coefficient, and any first-link-variation read set under test. Let Ω be a union of **whole** ratio-three cells containing the fine graph R₀-neighborhood of X. Delete cross-Ω links in the *operator* L to form the direct sum of its two principal compressions L₀. This comparison does not change the physical gauge action, scores, forest or signed measure. The Gram Q†Q stays in its original full cells and has no crossing term. Thus the deleted term consists only of original nearest-neighbor Wilson hops, with row and column sums at most eight; boundary endpoint distance from each x in X is at least R₀−1. The same accretivity lower bound applies to both principal compressions, including in arbitrary compact fields on either side.

Put M=2592, α=10⁻⁵, κ=α/2, and distance d the actual fine graph distance. Weighted conjugation by exp(α d(·,x)) changes the Wilson and Gram parts in row and column norms by at most

    8(exp(α)−1) + (exp(8α)−1) < 1/(2M).

The Wilson bound uses its eight signed neighbors. The Gram site block is exactly one pair of forest transports with coefficient 1/81, its row sum is one, and maximal fine distance in a 3⁴ cell is eight. This proves uniform site-block bounds ||G_xy||, ||(G₀)_xy||≤2M exp(−α d(x,y)) for G₀=L₀⁻¹, valid on finite tori with the seam. Weighted lattice shell sums are bounded by S(q)=(1+2/q)^4, since summing exp(−q distance) over the flat infinite lattice gives (1+2/(exp(q)−1))⁴ and a fundamental wrapped representative cannot increase it.

For a row x in X, insert the exact resolvent identity G−G₀=−G(L−L₀)G₀. Multiply by exp(κ d(x,y)), sum over y, and use the triangle bound on the one crossing hop. The crossing endpoints lie beyond R₀−1; split half of the remaining exponential in the a-sum to pay that distance. The result is

    Σ_y exp(κ d(x,y)) ||(G−G₀)_xy||
      ≤ D_R = (2M)² 8 exp(κ) S(α−κ) S((α−κ)/2)
               exp(−(α−κ)(R₀−1)/2).

It is uniform in the volume and compact gauge field, includes arbitrary colored end blocks, and moves strictly exterior Green dependence out of the local term, at a quantitative cost. The constants are deliberately coarse; no small-input physical RG-radius claim follows. Let Q₀ keep all whole-cell transports in the two blocks; for a local input row, replacing G by G₀ leaves retained variables from Ω only. Each fine site maps to its own root at displacement at most eight and order-normalized factor 1/9, so in weighted coefficient row norm the mean-row error is at most (12√3/9) exp(8κ) r D_R. The factor 12 bounds the finite spin-color row sum; the covariance error for local row pairs is at most D_R. Uniform corresponding bounds on both retained rows follow by replacing D_R by 2M S(α−κ). Let those row bounds be A and their difference bound δ_A. Local cubic coefficient variation then costs at most

    3 A² δ_A + 3(M δ_A + D_R A)

per unit input coefficient, versus δ_A for a linear input. Here each exact lift covariance entry is bounded by M and output radius weights are included in A and δ_A. External source label weights multiply unchanged. For higher degrees use the same telescoping product in each signed Wick matching; all source weights and actual supports must be paid, not silently averaged. These sums give a true coefficientwise deterministic projection error on the actual compact gauges rather than a numerical witness of smooth gluing.

If a single actual link derivative is supported inside Ω and its complete matrix/read support joins X, it does not differentiate the crossing term. The first derivative difference equals

    XG − XG₀ = −(G−G₀)(XL)G − G₀(XL)(G−G₀).

Using uniform weighted row sums for G,G₀, the finite weighted row norm of XL from the literal forest/hopping entries, and D_R for rows from X, gives the same exponential localization times an explicit product prefactor. The trace of the scalar weight derivative is localized to this finite derivative support and must remain with the exact w_L and the original gauge action derivative, not be treated as a separate positive ensemble. This first-mark statement keeps the exact ordered crossing/derivative terms for an admitted mark; it does not establish an all-order W5 geometry, forced-sector restoration, or cutoff-uniform source radius. In particular exponentiating the **complete** gauge footprint Ω in the original support norm may be expensive; the row estimate cannot replace that accounting.

## Ranked physical mixing test toward E08, not just a finite template

The local output above must next be lifted to the actual normalized interacting gauge-and-fermion source functional and E01's thermal operator basis. Pick the two genuine quotient representatives left by the accepted thermal equation/Bianchi/divergence relation matrix, and keep the relevant lower-dimensional terms and mass descendants where they belong. Specify each EOM/contact representative with its exact graded source variations before taking the quotient. Forward each independent physical insertion to its own genuine transfer slab using the existing source transport; if a channel's support spans more than one time slice, derive the actual slab operator, do not pretend it is a time-local multiplier. Keep the exact finite periods, actual signed Pfaffian normalizing trace, and ordered source convention. Test separated slab supports first; retain coincident control separately.

A candidate physical rank test uses the **actual** reconstructed positive thermal trace when the gauge-invariant odd insertion J_i has been transported as an operator. At separated time k and positive physical T, the genuine matrix is

    M_ij = Tr_phys(T^{N−k} J_i† T^k J_j) / Tr_phys(T^N)
         = Hilbert–Schmidt Gram of T^{k/2} J_i T^{(N−k)/2} / sqrt(Z).

This positivity is a Hilbert-space trace statement after exact same-law transfer, not positivity of a fixed-gauge Pfaffian and not a phase-quenched replacement. Order of the two odd sources and seam are fixed by the thermal trace transport; no exchange of odd factors is used to force positivity. If accessible, certify two independent physical matrix element rows between low-energy states (or a larger complete finite block) for these transported J_i. A lower bound on the smallest singular value of their overlap matrix, multiplied by the minimum true thermal weight of those rows, directly gives a lower bound on the true Gram. Such a rank enclosure must also survive physical rescaling and intended cutoff/volume range; finite positive T alone never guarantees a uniform nonzero lower bound. If transfer transport is not yet available for the tested composite channel, use only the actual signed source-correlator matrix with a rigorous rank enclosure, not the Hilbert argument.

Given exact midpoint/error matrices, demand σ_min(M_hat)>||M−M_hat|| and remove only the verified local mixing using same-law test rows. Hold out genuinely different supports/spectators and EOM/contact insertions, and test the complete remainder using true C14/C18 normalized bounds. The rank must not be learned from unweighted free/pointwise templates; no physical overlap bound is delivered in this packet. This identifies the minimum constructive rank gate, and the proven local projection gives the actual ordered operator to feed it.

## Replay and explicit limitations

    python3 e08_forest_local_source.py

The [frozen output](./e08_forest_local_source.log) checks exact rational inequalities for the all-compact weighted resolvent gap and tail, the literal 3⁴ forest range, and the three exact Wick signs on rational coefficients. The toy arithmetic control is not a measurement of a physical Gram or gauge density. The fixed-gauge theorem proves only the announced elementary localization input; a genuine interacting one-step marked norm theorem with normalization, ordered contacts, rough sectors and uniform scale gain remains open.
