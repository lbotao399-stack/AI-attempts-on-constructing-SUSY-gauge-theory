# C14: exactly positive antipodal adjoint marginal, with local mass-mark domination

Consider the original compact Wilson–Majorana thermal transfer on even N=2L, bare m=−t, 0≤t≤1/2592, physical Gauss projection, fixed original gauge coupling. No changes to the Grassmann orientation, seam, original signed denominator or regulator. Use [canonical transfer, Eqs. (2)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md#L28-L78) and the positive density factorization verified in [the original same-slice contact note](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9ade142dc232b4d63268204d4ae65179473f4998/n1/research/shaoyang-verified-evidence-20261126/C14/c14_original_spatial_current_contact.md).

In the original coherent representation write T=J*J, with J the kinetic half factor followed by the spatial multiplier, pairing factor, and frozen square root of the positive full hole Fock middle factor. The equivalent positive transfer S=JJ* acts at the measurement side where gauge multiplication and hole marks are both explicit. A nonnegative bounded gauge-invariant spatial adjoint observable E multiplies that physical slice middle factor; coherent differentiation or insertion gives J* E J on the kinetic side. Thus, **at exactly opposite time slices**, the actual signed unnormalized joint weight is

    Z(E,F)=Tr(E S^L F S^L)=||E^(1/2) S^L F^(1/2)||_HS² ≥ 0

for arbitrary nonnegative bounded adjoint gauge multipliers E,F, even selecting distinct adjoint backgrounds. Indeed, the two coherent insertions are J*EJ and J*FJ; cyclicity and J T^(L−1)J*=S^L give the identity, with no assumed gauge or slice commutation with S. Taking indicator multipliers gives positivity on all adjoint measurable rectangles, hence the projected joint marginal on these two time slices is positive (rectangles generate their product Borel σ-algebra; the projected original finite signed measure extends the nonnegative finite partitions). Its total equals Tr(S^(2L))=Z, the **original signed** thermal trace. Consequently its total variation is exactly Z. Unlike the generic half-history Gram argument, this uses equal segment lengths to get an individual square for *every* E,F, not a separate coherence assumption.

## Same original marginal with one or two true local mass marks

Keep all other slices at t. On the chosen first slice and site x, perturb the original mass by +s, so its one-particle matrix changes b_t -> b_t+s Π_x. In the frozen hole coordinates its derivative is X_x=dΓ(b_t^(−1/2) Π_x b_t^(−1/2)), with 0≤X_x≤c I and c=6/(1−t). It commutes with the gauge multiplication E, since both depend pointwise on the same spatial U and E acts as the Fock identity. Under the exact coherent product the marked differential at that slice replaces J* E J by J* E X_x J; at the opposite slice, an independent +mass mark similarly replaces F by F X_y. Negative t derivative at just that local site reverses the sign. No derivative of a moving polar factor is introduced; all factors are frozen at base t.

Thus each signed differentiated rectangle obeys

    0 ≤ Z_x(E,F) ≤ c Z(E,F),
    0 ≤ Z_xy(E,F) ≤ c² Z(E,F).

For the first inequality use positivity of the companion S^L F S^L and 0≤E X_x≤cE; for the second apply first to both endpoints in order, with nonnegative F X_y. There is no same-slice second-mark contact here. The marked measures on the entire joint two-cut adjoint σ-algebra are therefore positive and dominated by c or c² times the actual unmarked measure, uniformly in volume, coupling, and t on the cap. This is a strict source-normalized statement for these original local diagonal mass directions, even in bins of very low probability. It does not claim that all absolute canonical minors have this representation.

## What it does not handle

Two **unequal** time segments would instead produce Tr(E S^r F S^(N−r)), which is not a square; even positive transfer does not give its sign from this argument. The two-cut adjoint σ-algebra leaves other time slices and temporal-link data unmeasured; its total variation is a lower bound for that of the full signed history, not an upper bound. An all-slices mass derivative would mark interior slices, not merely the two measurement slices. Even with a positive marginal, arbitrary retained gluino minors need explicit exact coherent realizations with domination. This provides one rigorous uniform projected estimate on the full negative bare cap, but neither its lift to C14 nor the #166/#167 running mass trajectory is inferred.
