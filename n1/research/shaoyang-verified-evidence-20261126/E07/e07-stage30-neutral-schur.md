# E07: Signal-level conditional curvature error from the neutral Schur complement

Independent local finite calculation by OpenAI ChatGPT (Dot), human operator Shaoyang Guo. Uses the fixed Stage30 thermal fixture and its [conditional phase rectangle](./e07-stage30-conditional-rectangle.md), without modifying the frozen phase-reduction assets. This only encloses the conditional neutral comparator approximation on one specified previously audited small-link rectangle. It does not evaluate the five-dimensional cap average, the full signed Haar law, or an interacting coefficient.

## Exact neutral/charged decomposition

The only two non-Abelian links allowed to vary are e and f, the far parallel edges of the previous rectangle. Write their Hopf transverse amplitudes as r_e and r_f (square roots of u_e and u_f). The fixed clover rows are pure color 3: every link in their actual read sets is Abelian. The thermal seam is scalar in color. In the decomposition of the physical Wilson matrix into neutral color 3 and charged plane one has

    D = [[D_nn, B], [E, D_cc]],     S = D_nn − B R E,    R = D_cc⁻¹.

At fixed transverse amplitudes, the neutral link component is Ad(U)_33=1−2r² and is independent of longitude. Hence D_nn is constant in the two longitudinal phases, even when the amplitudes are positive. The neutral-to-charged column of Ad(U) has norm 2r sqrt(1−r²): directly multiply U σ₃ U† in the Hopf representation, whose off-diagonal entry is −2ab with |b|=r and |a|=sqrt(1−r²). Its derivative in the longitudinal phase costs no extra factor, since a carries a unit phase while b is fixed. Similarly multiply U† σ₃ U for the neutral-output row. Wilson forward/reverse spin projectors remain complementary and isolate the opposite hops; a single link costs at most its color rotation variation. Since both other links and the thermal sign preserve the splitting,

    ||B||, ||E|| ≤ b = 2(r_e+r_f),
    ||B_s||, ||E_s|| ≤ b_s=2r_e,
    ||B_t||, ||E_t|| ≤ b_t=2r_f,
    B_st=E_st=0.

These bounds hold at all longitudes within the fixed audited domain. Both the full inverse and the charged compression inverse are bounded by M=100/47 (same accretivity proof applies to the principal compression). In particular S⁻¹ is the neutral block of D⁻¹ and obeys the same bound M. Since ||D_cc,s||,||D_cc,t||≤2 and D_cc,st=0, resolvent differentiation gives ||R_s||,||R_t||≤2M² and ||R_st||≤8M³.

With s,t the two longitudinal angles, differentiate the Schur correction B R E, not a global absolute matrix entry estimate. The bounds are

    ||S_s|| ≤ Λ(b_s),    ||S_t|| ≤ Λ(b_t),
    Λ(p) = 2 M b p + 2 M² b²,
    ||S_st|| ≤ 2M b_s b_t + 4M² b(b_s+b_t) + 8M³ b² = Λ_st.

The 2, 4, 8 coefficients count the two off-diagonal cross terms, the four first charged inverse terms, and the mixed charged inverse term. Thus

    ||(S⁻¹)_st|| ≤ 2M³ Λ(b_s)Λ(b_t)+M² Λ_st.

This is O((r_e+r_f)²) (with the two-product term quartic), including a relation to the earlier exact all-orders zero at both amplitudes zero. Physical charge matrix is unitary and spin only. Therefore C_F=F_x S⁻¹ C⁻¹ F_yᵀ, and the same second derivative bound multiplies by ||F_x|| ||F_y||. No lifted inverse is substituted for the physical neutral propagator.

## Exact stencil incidence brings the bound to the observed comparator scale

For the frozen two-mark field, direct enumeration of the actual wrapped Stage30 clover paths gives **one** fixed marked bond occurrence at x and **one** at y; neither variable link is read there. A single marked fundamental link exp(.012 T₃) has chord distance at most .006 from I, and costs at most half that in the clover row. Hence ||F_x||,||F_y||≤h=.003. Take transverse amplitudes .003 and .004, and rectangle widths a=.006,b_phase=.007 at g=1. Substitution into the exact rational inequalities gives

    K_F ≤ 7.690711 × 10⁻⁷ per product of longitudinal angles;
    ||C_F − C̃_F|| ≤ 3.230099 × 10⁻¹¹ on the tested rectangle.

The preceding anchored-axis approximation uses the product weight w̃=w(s,0)w(0,t)/w(0,0) and additive axes C̃_F. The reweighting contribution is smaller here because the observable varies slowly from the center. Its axis center variation is bounded by h²M²[aΛ(b_s)+b_phase Λ(b_t)]≤1.163201×10⁻⁹. The exact physical denominator and weight retain exp(−S_W/g²) times the original oriented Pfaffian, positive on this audited cap; they are **not** replaced by a toy/reference measure. The previously proved mixed log-weight enclosure supplies ε_w=(16M²+4)ab_phase. For 2ε_w<1, exp(2ε_w)−1≤2ε_w/(1−2ε_w), so the additional normalization error is ≤7.516238×10⁻¹². The final deterministic error of the conditional normalized **F** axis-approximation is <4.0×10⁻¹¹ under those hypotheses. This compares two unevaluated conditional integrals; finite axis quadrature, arithmetic and complement errors still need separate budgets. It preserves the weight cross term rather than assuming independent physical phases.

## Cubic remains different

A common π Cartan rotation negates both signed transverse amplitudes and fixes the frozen Abelian exterior. Thus, for any gauge-invariant full tensor here, its analytic expansion in those amplitudes has no linear term at the commuting slice. This gives a quadratic suppression for the **difference from its commuting baseline**, not necessarily for the baseline itself. The cubic's internal lifted Wick covariance already contracts charged fields at zero transverse amplitudes and is not projected onto the neutral sector above. The actual four-corner finite mixed cubic tensor was 3.66250×10⁻¹⁵ at transverse amplitudes .003/.004 and 3.66277×10⁻¹⁵ at zero, whereas the zero-amplitude curvature mixed tensor was exactly structurally zero and printed 0. The small cubic number is numerical evidence, not an outward nonzero proof, and no signal-level cubic integration bound is implied.

Replay:

    OPENBLAS_NUM_THREADS=1 python3 e07_stage30_neutral_schur.py

The companion log records wrapped read counts, exact rational ceilings and the four-corner fixed-field witnesses. Neither the source values nor genuine Haar averages were measured with finite interval arithmetic.
