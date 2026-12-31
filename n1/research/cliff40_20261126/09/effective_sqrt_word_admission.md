# Actual effective covariance and relative Pfaffian admission by a square-root word algebra

Issue #143 / draft PR #208, parent W5 (Issue #119), C15. Human operator Renko6626; OpenAI ChatGPT Dot. Independent analytic note by proof_audit (AI); previous science head 42b6a249b3a3b2b3a58d07ca67a12e00f1f243f9. This is a sufficient input test at any declared actual stage, NOT a proof of the generated effective operator's admission, next-step contraction, or #146 ownership. In particular an endpoint decay or gap test alone is not the full gauge-read hypothesis used here.

Pins: W5 a901387556ac578738baa8c5e0c5360bcc865656, n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md eqs (7),(10),(14)–(20), operator/open_covariance_supplier.md eqs (5)–(13),(28); W2 72cd7b4a952082f23555239bfa7ea9eef3b4bca4, n1/research/october_route_20261125/w2_fermion_block/body_soul/reality_and_complete_sources.md; W5 8014eea95b68db9e201be6f1b2e8929e86e68a15, n1/research/october_route_20261125/w5_soul_step/fermion/connected_majorana_log.md; #142 0e175ed47901ee45e0e6d9fbf9d54a6476915191, n1/research/cliff40_20261126/08/interacting_forced_invoices.md. Prior local #143 word_tagged_wick_interaction.md and marked_pfaffian_chart.md. Native October connected cover and primitive locality at 3456e5e75cf8d4cd558955a5c7638fba2d68f464.

## 1. Exact entry-word data and positive prices

At a finite physical fine/coarse torus retain every spin/color coordinate, the actual thermal seam and the actual odd-ratio raw all-shortest-path Q. Let M=D_eff+Q^T Q be the ACTUAL effective pin matrix. Pick a reference invertible M0 with known local-read inverse A=M0^-1 on the declared all-compact real domain, and set Δ=M−M0. For example M0=D_W(m)+Q^TQ at the actual L; Δ=D_eff−D_W(m), not a change of Q. Another possible reference is the earlier lifted reference Schur with its own pin, but its inverse must independently be supplied; it is not assumed finite-range.

Use a finite/countable entry alphabet for each matrix W=A or Δ:

    W(U)=Σ_l f_l(U) E_{i_l j_l}.

E_ij is the matrix unit on the actual full spin/color/site spaces; all repeated address occurrences are retained. A word label has actual nonempty connected full gauge-read/source-endpoint support X_l (or a declared connected cover), containing both endpoint sites/parents. For a chart use full primitive enlargement including all original reads. Let c_l=coverNumber(B,X_l) in the original support convention. Fix a paid support exponent w≥0. Assume deterministic a_l≥sup_U |f_l(U)|, where the domain is EVERY real compact U required by the use, and additionally the stated common complex germs if derivatives are claimed. Define nonnegative p_l=√a_l exp(w c_l). Define

    H(W)=max(sup_i Σ_{l:i_l=i} p_l, sup_j Σ_{l:j_l=j} p_l),
    B(W)=sup_x Σ_{l:x∈X_l} p_l .

These are square-root absolute prices, not signed norms. All supports, labels, coefficients and majorants are fixed across U. With finite H,B each matrix representation is absolutely summable at each finite volume; row AND column sums of absolute coefficients are at most H(W)^2. Splitting a local matrix block into entries multiplies its price by the actual number of entries, not by a volume factor. Complex germs and coefficient suprema must be genuine; a pointwise operator norm or endpoint support does not by itself imply this data.

Matrix products concatenate only words whose adjacent matrix indices agree. Their complete supports overlap at the matched index site, so c_union≤Σc_l. A product word has coefficient majorant ∏a_l and square-root price at most ∏p_l. Preserve the entire list even if two products evaluate to the same entries. For rectangular matrices with shared index set the same construction holds.

## 2. Actual inverse and every local covariance word

Write H_A=H(A), H_D=H(Δ), B_A=B(A), B_D=B(Δ). Assume

    q=H_A H_D < 1.

Absolute row/column sums of AΔ are ≤H_A² H_D²=q². Schur's matrix-norm inequality gives ||AΔ||op≤q²<1. Because M=M0(I+AΔ), the ACTUAL inverse is the absolutely convergent operator Neumann series

    M^-1 = (I+AΔ)^-1 A = Σ_{n≥0} (−AΔ)^n A.

There is no approximation of the actual effective operator. At real compact U this is direct matrix algebra; on any common analytic domain with the same majorants the series converges normally and is the analytic inverse there. A uniform gap or Pfaffian orientation is not proved by invertibility alone. For example if Re M0≥γ0>0 and H_D²≤γ0/2 then Re M≥γ0/2. Otherwise require actual all-compact accretivity independently. Preserve actual Majorana transpose and B-reality in either case.

Expand each alternating product into entry words. Its row/column square-root price for n is bounded by H_A^(n+1) H_D^n=H_A q^n by summing one link index at a time. For a spatial hit choose an occurrence whose own support hits x. If an A occurrence is chosen, the remaining left/right chains each sum by row/column H, giving B_A q^n. There are n+1 such choices. If a Δ occurrence is chosen, obtain B_D H_A² q^(n−1), n choices. No unrestricted summation over initial lattice sites is used: the chosen label is anchored at the actual gauge-read hit. Thus the inverse alphabet has

    H_inv ≤ H_A/(1−q),
    B_inv ≤ (B_A + B_D H_A²)/(1−q)^2.

Both sums include repeated labels, positive majorants and absolute exhaustion. Zero Δ is covered by the obvious interpretation (only n=0 survives). These are explicit per-stage numerical tests, not a formal power-series order assumption.

Now let S=(C_f M)^-1=M^-1 C_f^-1. In the pinned spin basis C_f^-1 is a signed permutation at the same site. Right multiplication only changes the endpoint spin index and sign. Each matrix unit word becomes F_l=f_l E_{ij} times that fixed sign, with both endpoint sites still in its support. Since S^T=−S, write

    S=Σ_l S_l,     S_l=(F_l−F_l^T)/2.

Terms i=j vanish. For i≠j, S_l has only two coordinate endpoints, and ||S_l||op≤a_l/2≤a_l (the complex scalar times 2×2 skew block has norm |f_l|/2). Use the same conservative a_l as its normalized bound. Then covariance-word square-root HIT is ≤B_inv; the sum over words containing a given coordinate as either endpoint is ≤2 H_inv. The normalized antisymmetric block K_l=S_l/a_l (omit a_l=0) has operator norm≤1, hence Gram bound Γ≤1 and absolute row sum≤1 (or conservatively 2). This is an exact block decomposition, not a claim that a nonlocal inverse reads only its two endpoints: each word retains all intermediate physical gauge reads.

Consequently the direct-sum word-tagged Wick construction from word_tagged_wick_interaction.md applies, with independent formal internal Grassmann variables ξ_{l,i}, covariance diagonal in word tag K_l, and λ_i=Σ_l√a_l ξ_{l,i}. The induced covariance is exactly S. Formal Wick functional works also for singular K_l. Finite-word exhaustion reproduces physical Gaussian by absolute convergence; no inverse of an individual rank-two covariance is used. The prior local shifted-interaction admission must be checked using THESE actual full-support words and the actual physical source radii. A convenient internal auxiliary h_aux>1 gives the W5 repeated forest contraction ratio q_W=4 ε_exp K_row/[h_aux(h_aux−1)], where K_row≤2 and ε_exp is the separately proved complete expanded shifted interaction norm. No assertion of q_W<1 for an actual generated interaction is made. **Explicit group-action boundary:** this rank-two entry split does NOT preserve each label under H color rotations (which mix component entries). The sum is the exact covariant physical matrix, but the per-label moving joint source-site projection cannot be imported from an endpoint-only entry decomposition. To use the old S-only H compatibility graph one must regroup complete color tensors with their actual read support and reprice block size, square-root incidence and row cost, or supply the separately priced actual orbit action/read sets and projector. The rank-two proof is an exact local Wick/Gram and actual aggregate covariance supplier, not a new assertion of labelwise H covariance.

### 2a. Gauge-covariant label repair with explicit finite color overhead

The previous entry split is useful for the smallest normalized Wick blocks, but labelwise covariance can be restored without enlarging the spatial support. Assume the actual common real compact or complex-germ majorant domain is invariant under real site gauges, and the full actual inverse transforms as M^-1(U^g)=G_g M^-1(U)G_g^-1. Include every raw read-link endpoint and both matrix endpoint sites in each full support. For each inverse entry word F_l (before C multiplication / skewing) define

    Fbar_l(U)=∫ G_g^-1 F_l(U^g) G_g dprobHaar(g).

Only local site factors at those read/endpoint sites occur. Haar substitution proves each Fbar_l(U^h)=G_h Fbar_l(U)G_h^-1. Absolute uniform expansion at fixed volume permits averaging the sum, and covariance of the actual full inverse yields Σ_l Fbar_l(U)=M^-1(U). The same support and operator amplitude a_l hold by unitary real site actions and the triangle inequality. If an original complex tube is not gauge-invariant, first prove its gauge saturation has the same majorants or restrict the result to real compact values; no unpriced complex extension. On a common invariant complex domain the local finite Haar integrals of analytic labels are analytic by locally uniform majorants. The full gauge average of scalar cyclic trace labels can analogously ensure labelwise scalar invariance without an extra amplitude cost.

Gauge transforms preserve site/spin endpoints and rotate only the three colors. A fixed entry label after averaging has at most a 3×3 color block between the same two site/spin endpoints; anti-symmetrizing after C_f^-1 (which commutes with the real site color action and permutes spin at a site) yields a skew block supported on at most six coordinates. Its operator amplitude ≤a_l; normalized rows have sum≤6, Gram≤1. For each site/spin endpoint, sum of old prices over all its three original colors is ≤3H_inv per row or column direction. Thus its square-root incidence after anti-symmetrization is ≤6H_inv (per coordinate also), and the gauge-hit price is ≤B_inv because no new support is introduced. If raw endpoints were not included before the average, re-quote B rather than claim that formula. This is an actual covariant local-word alternative, not the rank-two cost for the same labels. Recompute W5 shifted interaction word-leg budgets and forest row constant with the enlarged color block. The external F/J/η action, radii, complete support, orbit read sets and projection cost must still be verified as before; the prior canonical H graph can use such invariant complete color labels with proper receipts, not automatically arbitrary gauge-dependent F or charged J. No full generated-interaction or cross-scale admission follows just from this repair.

## 3. Relative scalar Pfaffian, exact branch and support price

Both actual M0,M satisfy Majorana symmetry and the real positive Pfaffian conditions (e.g. uniform accretivity and quaternionic reality) on the full declared domain. Along M(t)=M0+tΔ, t∈[0,1], invertibility follows from ||t AΔ||≤q². The oriented Pfaffian ratio stays positive, and

    log[Pf(C_f M)/Pf(C_f M0)]
      = 1/2 Tr log(I+AΔ)
      = (1/2) Σ_{n≥1} (−1)^(n+1) Tr[(AΔ)^n]/n.

Derive by determinant identity and the branch continuous at t=0 (or direct Pfaffian derivative). On a common complex germ the same branch is analytic and exact. If no real class/positivity is admitted, this equation describes the branch along a nonsingular perturbation, not a positive physical law.

Expand the cyclic alternating entry words. Each nonzero trace word is closed at its matrix indices; all gauge-read supports remain. For absolute values the individual a_l exp(w c_l) are bounded by p_l², whose row/column sums are ≤H² and gauge-hit sums ≤B². Root at any hit occurrence and bound the remaining chain by row/column prices, dropping the final index equality only enlarges the sum. For n≥1 there are n roots of each type, so the rooted absolute log-Pf word budget is

    (1/2) Σ_{n≥1} [
      B_A² H_A^(2n−2) H_D^(2n)
      + B_D² H_A^(2n) H_D^(2n−2)]
    ≤ (B_A² H_D² + B_D² H_A²) / [2(1−q²)].

The 1/n in the trace series cancels the n position choices, not a volume or a missing factorial. If desired combine word with its real part on the real domain: sign/oriented total real by positivity, full support retained, complex derivative germ requires the corresponding analytic reflected representative. To assert local scalar invariance one needs the actual covariance of labels or supportwise gauge averaging, not simply that the global ratio is invariant.

This is an additional actual scalar supplier under a fresh optional activity quote, not an original Rep translation/affine-Hessian theorem. Its non-small part cannot be charged to a small scalar budget unless the displayed quantity and exp-minus-one price fit. Any held-U derivative chart uses actual full gauge-read guards and original joint catastrophe laws, with fresh numerical reserve. This result does not alone verify the rough-packet/global covered normalization.

## 4. Actual Q and complete source kernel application

For the physical centered odd L raw Q, each Q_{X,x} is L^-2 times a spin-diagonal adjoint shortest-path average, seam retained. Declare one entry label for each output spin/color at X, input spin-matching color at x in its L⁴-site cell, with support containing the full actual cell gauge-path reads and required primitive collar. At compact real U the entry majorant is L^-2. On the pinned complex oriented tube it is ≤2L^-2. If c_Q bounds that full cover and N_Q bounds the number of such coarse cell supports hitting any site, then

    H_Q ≤ 3√2 L³ exp(w c_Q),
    B_Q ≤ 36√2 L³ N_Q exp(w c_Q)

on that tube (drop √2 on real compact if desired). Count: row ≤3 L⁴ entries, column ≤3 entries, total per cell 12×3×L⁴. These are conservative, actual L-dependent, and do not assume Q coisometric on curved fields.

For rectangular products the entry expansion gives H(XY)≤H(X)H(Y) and B(XY)≤B(X)H(Y)+H(X)B(Y) by the same hit-position argument. Multiplication by a scalar c multiplies sqrt prices by √|c|. Thus actual mixed/retained/contact kernels M^-1 Q^T, Q M^-1 Q^T, M^-1 C_f^-1 have explicit local-read words. For example H(√L M^-1 Q^T)≤L^(1/4) H_inv H_Q. The source-free retained local identity term remains exact in the exponent. At each actual χ radius h and canonical η radii bounded by ρ*, the absolute weighted shift row is no larger than

    [√L h H_Q² + ρ*] H_inv².

Full support-weighted prices likewise follow from the product H/B formula, using a≤p²; no endpoint-only support substitution. The entry Q formulas are scalar l1 budgets, not individual color-covariant labels. For the actual canonical source graph, group Q into full color blocks or apply the same local gauge-averaging repair to the completed mixed, retained and contact WORD tensors (with their true fine/coarse endpoint actions); recompute the finite color support/incidence inflation before the S-only H graph. For arbitrary actual F(U) and J operators pay their genuine column,row,read,orbit and weighted source coefficients separately as in moving_projected_source_germ.md. Do not change physical h,ρ or commuting source radii to make the test pass. Source actions/interactions outside the admitted complete norm remain separate.

## 5. Nonempty reference data and variable scales

The actual bare reference A=(D_W(m)+Q^TQ)^-1 has the pinned all-compact grouped open-word supplier for each actual odd L≥3 and signed |m|≤γ_L. Split each box word block at its two endpoint projections into at most d_B² entry labels (actual full support unchanged). Its op majorant is (γ_L/100) r_T^(ns+ell), r_T=1−γ_L²/400, grouped s and d_B as W5 (5). Square-root price convergence requires the explicit stronger condition

    81 exp(w c_c) r_T^(s/2) < 1,

with c_c the actual native cover of one enlarged collar and polynomial hit-count factors as in the prior retained/open-word suppliers. This gives finite H_A and B_A for each declared L,B,s,w obeying the original nonwrap/geometry conditions. For a different effective reference one must supply actual analogous words; no bare operator bound transfers simply by renaming D_eff.

At variable scale k, retain all actual constants L_k,γ_k,s_k,c_c,k,H_A,k,B_A,k,H_D,k,B_D,k and the explicit numerical tests above (plus actual common-germ/held U and source-radius conditions). Since γ_L decays rapidly, the stronger square-root-word convergence can fail for a proposed varying schedule even when the bare inverse gap holds. A fixed-stage late β limit does not prove all-scale admission. Δ=0 gives a nonempty reference example; actual generated Δ must satisfy the stronger entry-word price H_D<1/H_A, actual curvature/rough-inclusive locality, positivity, complete shifted interaction radius and original chart invoices. No C15 score, Issue #146 contraction, or current-source closure is asserted.

Exact finite control and independent review are separate from the analytic proof; see verification below.


## 6. Verification and independent scope review

Independent proof_audit derived the effective inverse and relative Pfaffian word price from actual matrix indices and checked the local group average repair. Independent fresh_scope_audit checked all H/B and cyclic root constants, Q actual row/cell counts, source shift, nonzero Pf ratio branch and fixed vs varying stage. It rejected naive labelwise covariance of entry labels and required the explicit color-block/actual source-leg repair of §2a and §4 (implemented). PASS at the declared sufficient input scope; no assertion that the actual generated Δ passes. Distinct same-family AI reviews, not external human refereeing.

Root `python3 -I -B cliff40-09/verify_effective_sqrt_word.py`: exit 0, 4 exact inverse/trace levels and rank-two antisymmetry; 27 finite color permutation covariance controls and exact aggregate reconstruction. The finite subgroup controls are not actual SU2 Haar proof or physical lattice verification. 
`EffectiveWordAdmission.lean`: 14 audited declarations, actual finite matched-index row product, union-hit concatenation, square-root-to-absolute sum, alternating-price induction and geometric price identities, cyclic trace root cancellation and exact arbitrary-ring finite Dyson remainder. Actual operator convergence, local gauge read covariance, Pfaffian and chart/source estimates are the written pin-specific proof, not fully formalized physics.
