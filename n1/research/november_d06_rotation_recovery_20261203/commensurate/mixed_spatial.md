# A spatial plaquette defect paired with physical Majorana sources

At each original cutoff let C be a closed spatial Wilson word in one slice, u=1−tr₂(U_C)/2, with an ordered filling of L spatial plaquettes counted with multiplicity. Use an isotropic N⁴ lattice, N≥3, spatial P and temporal AP spin, β=4/g², 0<g≤1 and the full bare-mass cap |m|≤1/2592. Let ω be the normalized signed original functional. Its positive physical transfer trace gives a positive one-slice state. The ordered filling bound and 0≤u≤2 imply

    ω(u²) ≤ 2ω(u) ≤ 2 c_s L²/β,
    c_s = 2 log[9⁶ e¹⁸ (1−1/2592)⁻⁶] + 3 log 2.

This step only uses the spatial plaquette estimate in the actual physical trace. [Pinned one-slice law and constant, equation (11)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/wilson_signed_magnetic_contact/README.md#L136-L143) · [Ordered fillings and rational path representatives](gauge_comparison.md)

Let J be an ordered gauge-invariant polynomial on any one spatial slice with the original coincident-time coherent map Ĵ. For a monomial with bounded scalar spatial-link coefficient b and r physical smeared Majorana rows, use

    Φ_{j,a}(t) = a^{3/2} Σ_x f_j(t,x;U_t) λ(t,x),
    n_{j,a}(t) = sup_{U_t} [a³ Σ_x ||f_j(t,x;U_t)||²]^{1/2},
    M_a(J;t) = ||b||∞ (√18145/9)^r ∏_j n_{j,a}(t).

Here λ is the original dimensionless field; a^{3/2}=a³a^{−3/2} includes spatial quadrature and the physical field normalization. The row norm includes every spin and adjoint color component. Use gauge-invariant contractions on the physical Hilbert space. For a sum of monomials sum the corresponding M budgets, including every mixing coefficient. The full joint coincident map obeys ||Ĵ||≤M_a(J;t), with its prescribed contacts. Scalar spatial gauge multiplication by u commutes with the fixed-link coherent map, so the joint map of uJ at a coincident slice is uĴ. [Pinned coincident map and norm](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md#L120-L151) · [Physical smearing convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md#L155-L182)

For every temporal gap, including zero, the following estimate holds on this original signed law:

    |ω(uJ)| ≤ L √(2 c_s/β) M_a(J;t).                              (M1)

To see this put ρ=T^N/Tr T^N on the physical space and p=j/N. The normalized ordered trace is Tr(ρ^{1−p}uρ^p Ĵ). Factor it cyclically into X=ρ^{(1−p)/2}uρ^{p/2} and Y=ρ^{p/2}Ĵρ^{(1−p)/2}. In an eigenbasis of ρ, the weight ρ_s^{1−p}ρ_t^p is at most (1−p)ρ_s+pρ_t. Thus ||X||₂²≤Trρu² by Hermiticity, and ||Y||₂²≤max(TrρĴ†Ĵ,TrρĴĴ†)≤M_a² for arbitrary complex Ĵ. Hilbert–Schmidt Cauchy–Schwarz proves (M1). The endpoint powers with exponent zero act as the identity. At coincident time the scalar multiplication above supplies the actual joint insertion. Source order and the AP trace are unchanged. The proof includes signed and singular-Pfaffian backgrounds through the original transfer identity.

For independent cutoffs a and h=a/q, let R be a rational spatial rotation with denominator q and choose either spin lift S. Register the same compact physical tests on the rotated anchors. Push forward the spatial slots and act on each spinor test by its prescribed dual lift, with the conjugate action on barred slots. Use the actual rotated gauge paths in each gauge-dependent coefficient. At the two endpoints verify the indicated row norms and the ordered spatial fillings; for one elementary coarse plaquette L_a=1 and a staircase representative has L_h≤4q². The two signed evaluations of u times those respective Majorana marks satisfy

    |ω_a(u_a J_a)−ω_h(u_h J_{h,R})|
       ≤ √(2c_s)[ L_a M_a/√β_a + L_h M_h/√β_h ].                 (M2)

The same bound holds after summing endpoint costs against the absolute quadrature weights. For a common-time smear of the assembled J insert a Σ_t and use a Σ_t M_a(J;t) with its time test. For a separate spatial or spacetime anchor of the gauge defect use its bounded sum of absolute quadrature weights. At fixed q the difference vanishes as both β grow whenever the corresponding physical budgets are uniformly bounded. More generally the two displayed costs themselves may tend to zero. Different γ/spin conventions are handled by the declared lift on every slot. The negative central lift sign appears on each odd slot; all odd total vacuum readings vanish.

For example, use an even ordered product of two separately spatially smeared, gauge-invariant curvature–gluino rows on the same slice. A gauge clover made from paths of fixed physical side R₀>0 has adjoint row norm bounded by 2/R₀² by compactness; the same estimate holds for a unitarily transported staircase if it uses the same physical normalization. Pair the two full gluino spinors with prescribed smooth dual spinors. Bounds on the spatial test norms thus give M_a uniformly in a. The two smears and the gauge-defect anchor can be localized in mutually separated physical boxes, with the dressings included in the support collars. Spin and color remain in the actual source. [Pinned fixed-resolution curvature–gluino example](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md#L264-L288)

Equation (M2) establishes a zero limiting comparison for this centered gauge mark with a spin-carrying source. The uncentered WJ reading also contains the independent difference between the original J evaluations. Fine engineering curvature normalization, arbitrary temporal dressing, unbounded mixing costs, and the physical rotation of the spectator hierarchy itself require further estimates. The result uses spatial rotations preserving the one-slice dictionary and the original AP geometry. D06 and D10 are unchanged.
