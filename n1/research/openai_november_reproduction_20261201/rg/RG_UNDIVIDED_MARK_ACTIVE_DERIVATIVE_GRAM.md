# Finite-active derivative Gram for the complete undivided Majorana mark

Realize the complete marked polynomial as an augmented skew Pfaffian, or as a fixed linear combination thereof with the actual contact coefficients retained. Take the link endpoint indices and appended marks as active. In a chart where the complementary submatrix P is invertible and link-independent, write M=[[P,Q],[-Qᵀ,S]]. The exact undivided mark is Pf(P)Pf(E) with E=S+QᵀP^−1Q. Its link derivative necessarily includes all Ṡ,Q̇ source terms. If L is the link-tangent map of differentiated upper-triangular entries of E, then

    Σ_a |∂_a p|² ≤ |Pf(P)|² ||L||op² Σ_(i<j)|Pf(E without i,j)|².

The sum of squared minors equals Σ_j ∏_(ℓ≠j) σ_ℓ² under unitary skew congruence, where σ is counted once per pair. This holds at E singular and may be bounded by r τ^−2∏_ℓ max(σ_ℓ,τ)² for 2r active indices. No division by Pf(E) occurs.

To include singular P exactly, write M(U)=M₀+B W(U) Bᵀ on the fixed finite active span (including all coefficient vectors of link-dependent source columns). Expanding the exterior exponential gives p(U)=Σ_(I even) c_I Pf(W_I(U)); the c_I are full baseline cofactors with the active B-vectors inserted. Differentiating the finite list of W minors gives the exact link-conditional gradient quadratic form c*D c and intensity form c*G c, taken with the same positive cofactor envelope. Kernel G is contained in kernel D because vanishing on an open positive-density patch forces a polynomial identity. This preserves interference and works at zeros of the full matrices. The uniform comparison against the *different* original current's physical Gram and normalization remains open.
