# C14: complete original local mass source and its cutoff-uniform signed mass variation

Any site x (the probe is not conditioned on other field observables) is a genuine original degree-two scalar source. Introduce an even commuting nilpotent bookkeeping variable s, or differentiate an ordinary +mass shift s at zero. Define Π_x on the full four-spin by three-color components at that site and replace D_W by D_W+sΠ_x; this is gauge invariant. The original coherent operator derivative has the canonical two-spin by three-color hole generator and positive sign as in [the antipodal mass-mark calculation](c14_antipodal_adjoint_marginal.md).

## Exact retained source matching; both scalar and retained quadratic are necessary

At a fixed fine field, take the exact #166/#167 first fermion lift with the actual Q held fixed under this original physical source change. Put L=D_W+Q†Q and G=L^(-1), D'=3I−3QGQ†. The original marked coefficient from the exact Schur polynomial is

    3^(-6Vc) Pf(CL)/Pf(C) · exp[−χ^T C D' χ/2]
      × [ (1/2) Tr(G Π_x) − (3/2) χ^T C Q G Π_x G Q† χ ].

The first term differentiates the lifted scalar Pfaffian; the second differentiates D' because G_s' = −GΠ_xG. This is a complete single original mark when one retains every generated χ degree after multiplying the displayed factors; it is not obtained by post-lift scalar recentering alone. Under a mass-dependent extracted quadratic representation, its marked compensating factor must likewise be differentiated; the full combined factor is the displayed representation-independent derivative. If a nonconstant microscopic R is present, the derivative of its whole shifted integral is additional. Here the selected donor is the original bare input R=1. This algebra uses [exact lift (36), frozen #167](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9ce8a0d8426c15488b61b60059a7ffa06b4021a0/n1/research/cliff40_20261126/14/ward_period/ward_period_conditioning.md#L610-L628) and the every-order quotient of [#166](c14_pr166_connected_response_scope.md), but no replacement of its fixed-forest proof with a distinct kernel.

When the coarse Grassmann and all normalized gauge-kernel outputs are integrated, the marked numerator equals exactly the **unnormalized original thermal** derivative ∂_s Z_x(s)|_0. Reason: before differentiating, the normalized fermion insertion integrates to one in χ and the normalized retained gauge kernel integrates to one over outputs. The stagewise finite integration commutes with the derivative of the Grassmann polynomial, including Pfaffian zeros on the unlifted side. With a fixed retained gauge field, or conditioning on selected gauge bins, the quotient instead has that additional actual conditional measure; translation may no longer identify it with the vacuum pressure derivative below. This is the fully integrated quotient, not a uniform bound over #166's every fixed retained field.

## Actual connected trace and variation along the uniform bare mass at fixed gauge coupling

By spatial and temporal translation (the antiperiodic seam moves by an original spinor change of variables), all V=N^4 choices x have the same normalized C(t)=∂_s Z_x(s)|_0/Z(t). Since uniform m=−t decreases the mass at every site,

    C(t)=−(1/V) ∂_t log Z(t),       0≤C(t)≤6/(1−t).

Use the [exact thermal curvature/contact calculation](c14_signed_mass_curvature_susceptibility.md) and its [unitary original-lift refinement](c14_original_spatial_current_contact.md): with N temporal slices, centered uniform-slice hole relative generator A_c and physical density ρ, the connected integer-time susceptibility χ_int≥0 is the positive spectral quadratic form with the trapezoid kernel. The exact identity is

    ∂²_t log Z = χ_int − N Tr(ρ U* dΓ(b_t^(-2)) U).

In particular C′(t)≤6/(1−t)² as the positive part of the contact per volume, *not* an unsigned sum over V local covariances. No sign on C′ is inferred. For any [a,b] in the actual negative cap,

    ∫_a^b |C′(t)| dt
      = 2∫_a^b (C′(t))_+ dt + C(a)−C(b)
      ≤ 12[(1−b)^(-1)−(1−a)^(-1)] + 6/(1−a).

Equivalently, the contact-subtracted coefficient \(C(t)-6/(1-t)\) is nonincreasing. This is a cutoff-uniform absolute total-variation bound for the **dimensionless signed** complete local scalar coefficient along the entire original capped mass interval, using the original signed denominator and connected trace. For \(J(t)=\partial_sZ_x(t,s)|_{s=0}\), the left-hand side is equivalently \(\int_a^b|(J^\prime-JZ^\prime/Z)/Z|\,dt\), with all divisions at the same \(t\), not a ratio with a fixed endpoint denominator. If the gauge coupling, bare normalization, or physical source rescaling varies with \(t\), the corresponding additional derivative is not bounded here. It does not imply vanishing variation on a shrinking interval: the limiting endpoint difference remains unbounded by a modulus tending to zero. It does not control a dimensionful continuum-rescaled bare site bilinear, a gauge-conditioned mark, an absolute-in-U Pfaffian minor, or all canonical degrees. Thus this is a genuine finite/volume-uniform selected-source statement without new physical C14 closure.
