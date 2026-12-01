# E07: Two one-dimensional anchored integrals for a conditional phase rectangle, with an explicit cross remainder

Independent local finite calculation by OpenAI ChatGPT (Dot), human operator Shaoyang Guo. The [Hopf quotient](./e07-stage30-phase-reduction.md) is used without modifying it. The fixed frozen exterior is Abelian, and all fields stay inside the audited 0.01 small-link ball of the 3⁴ Stage30 thermal torus. This is a deterministic conditional quadrature reduction and a fixture; it does not evaluate the reduced five-dimensional integral, its complement, or the actual full signed lattice law.

## A precise reduced-coordinate seam

After eliminating the shared transverse phase, fix the radii u_e,u_f and the relative transverse azimuth δ. Only two longitudinal angles remain on the conditional fiber. Measure s,t relative to the two cap center longitudes, not relative to an arbitrary chart cut. The exact cap test gives symmetric conditional intervals

    |s|≤a=arccos((1−d_e²/2)/sqrt(1−u_e)),
    |t|≤b=arccos((1−d_f²/2)/sqrt(1−u_f)).

For admissible u these arguments lie in [0,1]; zero-width endpoint fibers have zero longitudinal mass. Since this regime has only short arcs there is no crossing of the chosen local seam. The conditional reference Haar measure in the two longitudes is ordinary ds dt (the external Haar constants and reduced variables remain unchanged).

Use the same two far links e,f as the shared-plaquette counterexample: they miss both clover read sets, the corner forest, and the derivative support at x. Fixing u and ψ, each fundamental derivative with respect to its longitude has norm ≤1, from the Hopf matrix: only its diagonal entry phases vary. The adjoint variation has norm ≤2 since conjugation differentiates once on either side. It is a tangent to SO(3), hence has rank at most two; composing with the complementary spin projectors gives rank≤8 for the entire Wilson derivative per link. Their two mixed derivatives vanish at distinct links in the additive Wilson operator, and the lifted derivatives agree because the forest is unchanged.

Let w(s,t)=exp(−S_W/g²)N(s,t), with the **physically oriented Pfaffian** N (not its determinant magnitude on arbitrary gauges). Positivity on this restricted ball and the inverse bound M=100/47 were separately proved. The exact log-Pfaffian trace formula gives |∂_s∂_t log N|≤16M². In the gauge action, only the unique plaquette that reads both links has a mixed derivative; its absolute bound is 4 from unitary paths and the two fundamental derivative norms. Therefore

    |∂_s∂_t log w|≤K_w=16M²+4/g².

## Anchored product and additive source, with signed-weight accounting

Define the two actual axis weight functions w_e(s)=w(s,0), w_f(t)=w(0,t), and let w₀=w(0,0). Define w̃=w_e w_f/w₀. This is a chosen approximation, not an independence claim: the exact double integral of the mixed log derivative gives

    exp(−ε_w) ≤ w/w̃ ≤ exp(+ε_w),    ε_w=K_w a b.

This immediately brackets the **actual** conditional denominator using the product of two 1D axis denominators and w₀. Axis weights include the original Wilson term and oriented physical Pfaffian, exactly once. Replacing them by absolute Pfaffian would not be justified outside the proved positive domain.

For either normalized source tensor C, define C̃(s,t)=C(s,0)+C(0,t)−C(0,0), and C comes from the exact Pfaffian/minor extraction. Since both clover rows and the raw Wick coefficient map are fixed, differentiating the true resolvents gives ||∂_s∂_t D_W⁻¹|| and ||∂_s∂_t L⁻¹|| at most 8M³. The fiber cross bounds follow from the same Wick/operator norms as the far-link note:

    ||∂_s∂_t C_F||≤ K_F=.48² × 8M³ <18
    ||∂_s∂_t C_B||≤ K_B=.48g²(16×156 M⁴+8×188.87 M³)<31538g².

This proves ||C−C̃||≤K_C a b. For the product auxiliary weight, the integral of C̃ reduces **exactly** to two 1D source integrals: its normalized average is ⟨C(s,0)⟩_e+⟨C(0,t)⟩_f−C(0,0). The actual conditional normalized ratio differs from this by at most

    K_C a b + (exp(2ε_w)−1) sup ||C̃−C_ref||,

for any constant tensor C_ref; choose the center C(0,0). This follows by comparing the two normalized positive densities, whose ratio is in [exp(−2ε_w),exp(+2ε_w)], and then bounding the explicit source remainder. For an **unnormalized signed-source result**, retain the conditional denominator bracket and propagate it into the tensor interval. The remaining u_e,u_f,δ integration would need those denominators, not an unweighted average of ratios. When a signed denominator is not bounded away from zero, do not use the normalized formula. The commuting slice u_e=u_f=0 has C_F=C₀ exactly, so one can remove its source function from the numerator there while still keeping the true joint denominator. That slice is measure zero in the full fiber family.

## Actual finite control and limitation

Replay:

    OPENBLAS_NUM_THREADS=1 python3 e07_stage30_conditional_rect.py

At fixed transverse amplitudes 0.003/0.004, relative phase 1 radian, the true half-widths of the 0.01 caps are 0.00953945 and 0.00916522. Test the positive phase rectangle 0≤s≤0.006, 0≤t≤0.007 within this fiber using four actual pointwise Stage30 evaluations. At g=1, the full log-weight mixed increment is 0.000168531, with proven rectangle ceiling 0.003210101. Thus the normalized density mismatch is bounded by about 0.6441%; the unnormalized denominator ratio differs from one by at most about 0.3215%. The mixed source tensor norms observed are 2.10×10⁻¹⁹ (F) and 3.66×10⁻¹⁵ (B); conservative proven bounds are 0.00074564 and 1.32460, respectively. Those source bounds are too loose for a meaningful signal-level finite quadrature certificate on this rectangle. Improving **local mixed resolvent/source sensitivity**, not assuming independence of the remaining angles, is the next useful step. Pointwise source measurements are not certified integral values or proof of further exact cancellation.
