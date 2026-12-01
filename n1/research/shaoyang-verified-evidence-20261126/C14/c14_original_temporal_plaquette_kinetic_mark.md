# C14: original temporal plaquette mark with relative kinetic domination

Use the canonical original thermal Wilson–Majorana transfer on the physical gauge-invariant Hilbert space, at t=−m∈[0,1/2592], original β=4/g²>0. Its positive spatial/Fock density M=vF_m is that of [the original coherent transfer (1)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md#L10-L94), and T=M^(1/2) K M^(1/2). Work in the corresponding temporal-gauge kinetic convolution and restore the original gauge projector. An individual temporal plaquette carries one factor k_β(U,V)=exp[−β+β τ(UV⁻¹)], τ=ReTr₂/2 in the original fundamental Wilson normalization. Temporal sign/material in the fermion overlap is not altered.

## A nontrivial original bounded kinetic mark

Choose one temporal plaquette p and an externally chosen fixed s∈(0,β), and insert the gauge-invariant even observable

    O_s(p)=exp[−s τ(U_p)] .

This is a genuine finite local observable of the original fields (with the original two spatial and two temporal links), not a change to the whole action or a normalization of the measure. In temporal gauge its marked kernel on this one spatial edge replaces exp(−β+βτ) by exp(−β+(β−s)τ); **the unmarked scalar exp(−β) is retained**. All other edges and the Majorana factors are unchanged.

For SU(2) class function exp(x cos θ) the central convolution eigenvalue on spin j is λ_j(x)=2I_(2j+1)(x)/x. This follows from Haar sin²θ, character sin[(2j+1)θ]/sinθ, and the modified Bessel recurrence. Its convergent series is

    λ_j(x)= Σ_(k≥0) (x/2)^(2j+2k) / [k! (2j+1+k)!].

Every coefficient is positive; hence λ_j(β−s)≤λ_j(β) for every integer/half-integer spin j, strictly for β−s<β. At fixed p, exact tensor convolution gives 0≤K_s≤K in quadratic form. The edge mark is gauge covariant under simultaneous independent left/right rotations at each endpoint, so gauge projection preserves the ordering. With D_s=M^(1/2)K_s M^(1/2), the **actual marked kinetic transfer** obeys 0≤D_s≤T. This second inequality is spectral, not the false inference from a pointwise ordering of kernels (and O_s is pointwise >1 on some plaquettes).

On the original signed thermal denominator Z=Tr(T^N), the normalized signed insertion therefore lies in [0,1]. Two such marks at adjacent distinct temporal intervals produce exactly Tr(D_s D_u T^(N−2))/Z, which is bounded in absolute value by 1 using the relative factors D_s=T^(1/2)A_s T^(1/2), 0≤A_s≤I, and thermal spectral Cauchy–Schwarz. Its sign need not be positive. Multiple marks on distinct spatial edges in the same kinetic interval commute at the **convolution** level and give the same relative form order by tensor positivity; on a single edge replace s by the sum of its marks and require the total <β. This is actual volume-uniform control throughout the original negative bare cap, independent of an ultraweak choice. It is not a claim about arbitrary temporal fermion sources, an entire signed history before integration, or the tuned physical trajectory.

## Exact obstruction for the standard temporal Wilson deficit

The ordinary temporal energy insertion 1−τ changes the marked single-edge convolution to a constant times (λ_j(β)−λ'_j(β)). The physical β derivative also contains the constant derivative from exp(−β), which is precisely this form up to sign. Positivity of the same series gives β λ'_j(β)/λ_j(β)≥2j, so the **relative single-edge kinetic** eigenvalue 1−λ'_j/λ_j tends below any constant as j increases. There is no finite absolute relative form bound on the full kinetic Hilbert space for the ordinary temporal plaquette deficit, despite pointwise 0≤1−τ≤2. Nor is the unbounded high-spin direction removed merely by Gauss projection: a closed spatial spin network on a four-edge elementary loop through the marked edge, with all edges carrying spin j and singlet matching at vertices, is an invariant vector; tensor Fock with its gauge-singlet vacuum before the spatial congruence. The K_s/K ratios on spectator edges cancel, preserving the same divergence. The invertible fixed-volume spatial/Fock congruence cannot repair relative form domination. This does not show that the normalized ordinary plaquette expectation diverges; the trace may pay actual spectral weights. It explains why differentiating the finite mark’s order at s=0 cannot give a bounded two-sided physical temporal current.


## Damped original temporal derivatives and independent replay

For complex \(s\) in the disk \(|\beta-s|\le\beta\), the positive coefficients give the uniform relative bound \(|\lambda_j(\beta-s)/\lambda_j(\beta)|\le1\). The original scalar \(e^{-\beta}\) is not renormalized. Tensoring with the untouched edges and restricting to Gauss still gives a contraction between the two unmarked kinetic square-root factors. The polar factor of \(K^{1/2}M^{1/2}\) then gives a contraction \(A_s\) with \(D_s=T^{1/2}A_sT^{1/2}\).

For real \(0<s_0<\beta\), any radius \(r<s_0\) is inside the proven disk. Applying Cauchy to each diagonal spin coefficient gives uniform relative operator derivative bound \(n!r^{-n}\); the resulting power series converges in operator norm on smaller circles. Differentiating the original mark yields \((-\tau)^n e^{-s_0\tau}\). In particular this actually controls damped temporal polynomial marks on the same normalized thermal trace; it does not give a uniform as \(s_0\) tends to zero. The high-spin counterexample above explains why such a limit does not follow. Different intervals with bounded relative operators can be combined by trace Hölder with the original \(\operatorname{Tr}T^N\); same-interval marks need their verified joint relative convolution (as above for undifferentiated compatible marks), not multiplication of abstract contraction bounds.

Independent mathematical review checked the Bessel normalization, Gauss restriction, high-spin obstruction and complex interior. Run verify_temporal_kinetic_character_coeffs.py for 495 exact checks of normalized Haar character coefficients against the power series using exact Chebyshev polynomials and Haar moments. This is an algebra replay, not an evaluation of the full signed trace.
