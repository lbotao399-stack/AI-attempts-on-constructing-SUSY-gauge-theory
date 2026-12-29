# Quantitative conditional UV flatness of the induced physical NP arrow (Dec29)

Companion to the twice independently narrowly accepted conditional nonzero N10→N6 physical lower-filtration theorem. This sharpens the meaning of nonperturbative: for the actual original normalized finite cohomology lines, the nonzero induced extension is smaller than every weak-coupling power. Uses the existing original Ring(5) estimates, not any assumed high numerical coefficient or instanton approximation. ξ≠0 and same original selected physical comparison/BM inputs remain required to know the coefficient is nonzero.

## Fixed physical extension and moving normalized cohomology lines

Consider the exact physical scalar filtered complex on the truncated grades through N10 (in the relevant source/target chain); pure physical q increases the assigned engineering order by 1/2. Its adjacent filtration differential between the one-dimensional diagonal physical classes at (N,r)=(10,5) and (6,2) is a fixed linear map K_phys on the fixed physical quotient: choose a representative top cycle, apply q and take the lower diagonal cohomology. It is independent of adding lower fields or changing a representative by a diagonal q boundary, by the same exact square-zero/spectral filtration argument in the prior source. The theorem proves it is nonzero under ξ≠0. Fix once nonzero generators x_* and y_* of these *physical associated cohomology lines*, and write K_phys x_*=k_* y_* with k_*≠0. These are fixed physical local fields modulo actual boundaries in their assigned associated grades, not scale-dependent fitted normalizations.

In the original normalized finite reduced complex T_l let x_l,y_l be norm-one orthogonal cohomology representatives on the respective exact diagonal blocks, with all input and target tops assigned as in First. The fixed finite orthogonal cohomology projections have norm one. The filtered pair-cancellation maps i_l,pi_l have uniformly bounded norms (First §2), with exact compatibility and filtered inclusions. Define F_l=I_l i_l, the actual filtered chain embedding into physical coordinates, and set the conjugate comparison charge T_l=e^{iθ_l}M^{-1/2} (F_l)^-1 q F_l on its image. More precisely qF_l=M^{1/2}e^{-iθ_l} F_l T_l, so no inverse outside its image is needed. On the two associated cohomologies let
   [F_l x_l]=mu_{x,l} x_*,    [F_l y_l]=mu_{y,l} y_* ,
with nonzero mu_{x,l},mu_{y,l}. By naturality of the induced lowering map for this exact filtered chain identification (or directly apply the chain identity to x_l, take lower associated q modulo boundaries), the normalized extension coefficient satisfies
   kappa_l=e^{iθ_l} M^{-1/2}(mu_{x,l}/mu_{y,l}) k_* .
A strict-lowering component of F_l merely contributes a lower q-boundary in the induced target; that is why no uncontrolled raw moving-section offdiagonal coefficient enters. It is essential that this is the induced cohomology map, not an individual raw matrix element before canceling diagonal boundaries.

## Bounds from original actual I_l

Write physical quotient field weights w_x=25/2 and w_y=7. Ring blob 4629843c811d36c8e112872260f01e1b62331204 (5) and Curl blob f37f07a161c5b09b9a96e44e9a544a7c2a681d17 §2(7) give, with epsilon=1/100 and fixed finite complements,
  ||I_l^{-1}V|| <= C M^{w-4+2epsilon}||V||  (V of total field top w);
  |(I_l u)_{w',beta}| <= C M^{4-w'-|beta|+2epsilon}||u||.
Here beta on the second row denotes the ordinary profile derivative multi-index, not the First filtration. Only top total order w'+|beta|=w contributes when taking the associated class at that w. A fixed linear physical quotient map from the top cycle space to its cohomology line therefore costs a fixed constant, and i_l is uniformly bounded. Applying the direct bound gives
   |mu_{x,l}| <= C M^{4-w_x+2epsilon},
   |mu_{y,l}| <= C M^{4-w_y+2epsilon}.
For the reverse, choose a fixed actual field representative of the associated cohomology generator x_* at top w_x, with q-image only lower filtration; similarly for y_*. Apply I_l^{-1}, then the bounded pair projection pi_l and the top-grade projection followed by the norm-one orthogonal associated cohomology projection. By exact filtered chain equivalence this yields a representative of mu_{x,l}^{-1}[x_l] (respectively mu_{y,l}^{-1}[y_l]). Its norm is |mu_{x,l}|^-1 (respectively |mu_{y,l}|^-1), while original inverse estimate and uniformly bounded projection maps give
   |mu_{x,l}| >= c M^{4-w_x-2epsilon},
   |mu_{y,l}| >= c M^{4-w_y-2epsilon}.
No bound on the exact high physical primitive norm beyond its being one fixed field is used here; the constants depend on the fixed finite physical top representatives and cutoff but not l. This uses only the actual original top quotient, never assumes an unweighted arbitrary coefficient matrix has a power bound.

Combining these four inequalities with the exact induced map relation and fixed nonzero k_* proves
   c' M^{-6-4epsilon} <= |kappa_l| <= C' M^{-6+4epsilon} .
All coefficient comparisons use the same original selected A and actual common scale M=a_l^-1 and the phase of the normalized charge. The exponent is exactly the engineering difference w_x+1/2-w_y=6, up to the explicitly retained original normalization losses. This makes the NP character of the map quantitative, not just the fact that formal Q_n preserve N.

The previously established canonical running-law note twist-comparison-actual-same-chiral-index-sector-and-flat-scalar-log-rate-dec28 §3 pins beta_l/log(1/a_l)→3/pi² and g_l²=4/beta_l along the original matched selected interior scales (with old-to-Common comparison as required). On that same trajectory g_l² log M→4pi²/3. Hence
 -8pi²-(16epsilon/3)pi² <= liminf g_l² log|kappa_l|
 <= limsup g_l² log|kappa_l| <= -8pi²+(16epsilon/3)pi².
In particular |kappa_l|=o(g_l^m) for every fixed m>0. These bounds are enough for genuine beyond-all-orders flatness and place it near the dimension-six one-instanton log scale, but they do NOT prove the exact limit -8pi² in this high-field normalization: the original Ring eps=1/100 losses were kept. To sharpen to that exact limit one would need two-sided subpower (e.g. polylog) amplitude comparisons for these particular high associated physical cohomology lines, or an accepted arbitrarily-small-eps bound for the SAME chosen normalized field maps. The separate exact low scalar ξ log-rate does not automatically furnish those high-field amplitude rates. No coefficient value or semiclassical prefactor, no identification with an individual raw Q_n, and no unconditional statement of ξ.

This is an algebraic consequence of the exact physical filtered chain and original norm bounds plus the prior conditional nonzero extension theorem, not a new numerical physical integration. Independent narrow mathematical review ACCEPT under the stated assumptions; separate source receipt records its scope. The only post-review edit was renaming amplitudes to mu_x, mu_y to avoid collision with lattice spacing.
