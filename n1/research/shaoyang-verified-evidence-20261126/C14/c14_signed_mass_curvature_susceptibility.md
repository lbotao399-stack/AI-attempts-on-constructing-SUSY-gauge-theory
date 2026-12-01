# C14: replace the mass–mass spectral sum by original free-energy curvature

Keep the original signed thermal transfer of [#161 at 47d2c5de](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47d2c5de6e57f84328261c47aefac4ae17a6a7fb/n1/research/team_20261124/c14/negative_mass_spectrum/reduction.md#L3-L38), with b_t=1−t+W_sp, m=−t, and original Z=Tr T^N. This sharpens the mass-side factor in the [exact midpoint bound](c14_signed_mass_integrated_zero_mode.md); it does not assert control of arbitrary retained sources.

## One physical second derivative, including the same-slice contact

Freeze t, factor the positive hole Fock density for b_t, and let K denote the physical contraction taking a Fock/site-dependent density to the invariant Hilbert-space transfer, including the fixed pairing/spatial multiplier and kinetic sandwich. In the lifted Hilbert space the one-particle positive matrix H=b_t^(-1) acts on holes, with the original canonical spin multiplicity two. On hole sector r define X=dΓ(H), Y=dΓ(H²). Derivatives of the exterior factor of I−sH in the exact t+s transfer have middle terms −X and X²−Y. This can be checked in the eigenbasis, where the derivative of ∏_(i in holes)(1−s h_i) has second derivative (Σh_i)²−Σh_i². In particular 0≤Y≤6N³/(1−t)².

Factor the transfer at frozen t as T=J*J, from the exact positive middle operator and K. Polar decomposition gives J=U sqrt(T), where U is a partial isometry, isometric on supp T. Relative first and second transfer insertions are A=U*XU and B=U*(X²−Y)U. No spectral lower bound on T is needed. Exactly on supp T,

    A²−B = U*YU − U*X(I−UU*)XU ≤ 6N³/(1−t)² .

In particular the sign of A²−B cannot be assigned from pointwise hole algebra alone; kinetic sandwich and physical projection contribute the nonnegative compression defect with the displayed negative sign.

Set ρ=T^N/Z and A_c=A−Tr(ρA) on supp T; extend by zero off supp T. The exact product rule for N transfer factors gives

    ∂²_t log Z
      = N Tr ρ(B−A²) + N Σ_(r=0,...,N−1) Tr(A_c ρ^(r/N) A_c ρ^(1−r/N)).       (1)

Indeed r=1,…,N−1 are the ordered pairs of distinct perturbed slices per reference slice, and the r=0 term is Tr ρ A_c². Together with the explicit contact it reproduces N Tr ρ B and subtracts N²(Tr ρ A)². Use ρ⁰ as the support projector if working with bounded form factors. The kernel for the ordered distinct-slice sum after adding r=0 is symmetric under trace (average it with its r=N endpoint counterpart), equal to the trapezoid average of p^θ q^(1−θ). For positive eigenvalues its convex interpolation is pointwise larger than the midpoint average; the same holds at zero by continuity of the midpoint and positivity of the endpoint term. Hence the true physical midpoint mass susceptibility obeys

    0 ≤ χ_t(A_c) ≤ ∂²_t log Z(t) + 6N⁴/(1−t)² .                      (2)

The bound keeps the original signed denominator and never estimates pointwise rank of the #161 auxiliary projection. The local contact has only O(N⁴), versus O(N⁸) from squaring the naively summed mass operator. In the [spatial average bound](c14_signed_mass_integrated_zero_mode.md), this means L_A ≤ (∂²_t log Z)/N³ + 6N/(1−t)². If one measures the compression variance and Y expectation, (1) may be considerably sharper; (2) does not imply bounded L_A.

## Mass integration instead of pointwise thermodynamic second derivative

Let h(t)=−∂_t log Z=N Trρ A. Integrating (2) exactly gives

    ∫_a^b χ_t(A_c) dt
      ≤ h(a)−h(b) + 6N⁴ [(1−b)^(-1)−(1−a)^(-1)].                 (3)

Thus for a physically projected averaged spatial probe O, an independent bound L_O(t)≤M_O along the mass segment supplies

    |C_b−C_a|² ≤ (b−a) M_O
       [(h(a)−h(b))/N³ + 6N((1−b)^(-1)−(1−a)^(-1))].

The input h(a)−h(b) is an endpoint observable on the *actual signed original thermal law*, not a pointwise derivative whose denominator is a comparison partition. The O(t) contact for mass-dependent probe realizations remains separate.

At a width Δt≈1/log N, even taking the endpoint difference zero leaves the upper term O(N/(log N)^2) if M_O=O(1). To obtain a bounded result from this bound alone would require e.g. M_O=O(log² N/N) and matched endpoint control, or a cancellation against the actual contact using the exact trace in (1). This is a precise residual scaling of this proof, not a claim of divergence of the actual centered signed coefficient. Uniform temporal screening of relative correlations would imply much better L_A directly, but neither #161's comparison nor the all-slice finite local bounds establish it. General coefficientwise absolute C14 norm and sign sectors remain open.
