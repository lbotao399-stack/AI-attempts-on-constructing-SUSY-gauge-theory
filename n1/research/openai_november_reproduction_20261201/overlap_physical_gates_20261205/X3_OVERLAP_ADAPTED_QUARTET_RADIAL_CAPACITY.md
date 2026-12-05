# Adapted local C14 pressure: conditional quartet cancellation and thermal-width threshold

This sharpens the compensated weighted test in X3_OVERLAP_ADAPTED_COMPENSATED_WEIGHTED_PROBE.md. Keep actual admitted AP Majorana F_m=D_m+tP, actual positive raw Pf q_m, actual Wilson/collar law, t~N^-1,m=κ/N², and the same adapted positive exponential site weight W. This supplies a checkable actual-same-exterior conditional criterion; no claims that the conditions hold on all rough fibers.

## Conditional Schur detector, before averaging

At fixed exterior, consider any measurable family of the actual conditional gauge variables, including several non-Abelian compact links; no independence is needed. In a real-compatible isometric spin/color basis or chart, split C_charge F_m into hard block H, cross A, and a skew soft block. If H is invertible, exact skew Schur gives
  q_m=|Pf H| |Pf S|, and (C_charge F_m)^-1=diag(H^-1,0)+T S^-1 T^T,
where S is the exact skew Schur complement and T has identity in the soft row and the actual hard-to-soft correction in its other row. The Pf signs are the original global phase; absolute factors in the bound are justified by q_m≥0 exactly. Restore the terminal contractions and Majorana reader, and suppose the condition below is certified for this actual chart.

Let I_H and I_S be the hard and soft terms of F_m^-1 after its original charge factor. Suppose in the chart:
- The soft block has skew rank four and its two singular pairs lie in [c g,C g] for a positive scalar g(U), not merely g to one power. This may describe a fully regularized quartet even if g tends to zero with m. Then |Pf S| comparable to g² and ||S^-1||≤C/g.
- The hard adapted reader ||B^1/2 I_H W^1/2||_HS is O(1), and the left and weighted right endpoint factors in B^1/2 I_S W^1/2 cost O(1), so ||B^1/2 I_S W^1/2||_HS≤C/g with original packets.
- For the positive terminal part, the hard defect term ||Q(B I_H−I)W^1/2||_HS≤C sqrt(m/α), α=t/(1+t), and the left soft terminal endpoint factor in Q B I_S W^1/2 is ≤C sqrt(m/α), without changing the same physical right packet. Consequently its norm is ≤C sqrt(m/α)/g. This assumption is essential; rank alone does not bound the physical terminal geometry.

The exact compensated result then gives **pointwise in this chart**
  q_m (R_ξ−1) ≤ C ξ m |Pf H| (1+g²)
for ξ=O(m), by canceling the two soft factors between the inverse square and the true lifted Pfaffian. This uses no normalized cofactor at a massless zero and no extrapolation across a hard-block singularity. If the soft block has skew rank 2, its Pf weight gives only one singular factor, and the same inverse-square calculation leaves 1/g. If skew rank 4 but condition number wildly diverges, the residual factor can be s_large/s_small. Chiral/Kramers and overall index zero do not by themselves imply the above source-modified balance: P can lift one nearzero chirality more strongly than the other. A proof based solely on a native Wilson H gap or index cancellation still misses both points.

## Actual relative conditional capacity

Use the exact conditional gauge weight w_ext (including original Wilson and collar) throughout. A sufficient contribution to a bounded adapted microscopic moment from chart E is
  ∫_E |Pf H| (1+g²) w_ext ≤ C ∫_all q_m w_ext
uniformly or with an integrable exterior-dependent constant in the actual exterior law. The denominator is the full actual native conditional normalization, not q_m conditional on E or the pure Wilson denominator. Multiple charts require a summable bound on the left over accepted adapted marks. An off-staple resonant chart can meet this test if one has a reference set of legal values with a comparable hard pressure, soft singular scale bounded below by a fixed number, and collar/Wilson mass large relative to the resonance cap. Then pointwise hard-shell ratios plus the real Haar/Wilson integrals give the needed factor; in particular a cap at energy cost e relative to the reference affords an e^-β e with the appropriate radial/spherical volume factors in the same exterior. No such uniform atlas or repair image coverage is assumed.

If instead normalizing only on one radial chart E, whose hard weight is explicitly comparable to a true radial reference μ_E, the precise penalty is controlled by
  E_{q_m w_ext|E}(R_ξ−1) ≤ C ξ m (1 + 1 / E_{μ_E} g²).
Thus on a genuine aligned thermal scale a~β^-1/2 with g~sqrt(m²+a² y²), and bounded moments/positive width for y, this gives O(ξ m β), not O(ξ m). Recovering bounded donor mean needs a true rarity factor O(1/β) for this resonant subensemble (or sharper soft geometry), rather than merely proving transversality of the exceptional radial mode.

## Exact scalar test showing the thermal threshold is sharp

Take nonnegative conditional radial Haar/Wilson model dμ_a(y) with uniformly bounded second moment, e.g. uniform y∈[-1,1] or normalized z²e^-z² near a regular SU(2) radial chart after rescaling. Set a rank-four skew model soft block equal to gJ_4, g²=m²+a² y², where J_4 is orthogonal skew. Then q_m is exactly g² up to constant hard weight and the selected inverse-square normalized in this actual Pf-tilted chart is exactly (m²+a² E_μ y²)^-1. This scales a^-2 in the thermal a≫m regime, despite a fully balanced quartet and D-independent hard weights. For a rank-two soft model with flat real local density crossing a nonzero radius, q_m=g, and donor inverse-square integral contains ∫dy/g ~ a^-1 log(a/m), so the corresponding conditional moment is ≍a^-2 log(a/m). These are diagnostic algebra/radial examples, not fabricated conclusions about the actual SU(2) shifted spectrum. They show why same-exterior transversality and quartet degree are only ingredients: an actual adapted law needs pressure outside the resonant chart or another bound on its normalized weight. No score claim.
