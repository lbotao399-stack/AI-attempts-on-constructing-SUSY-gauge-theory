# C14: exact mass-integrated centered response and its single spectral target

Use the original unfluxed thermal regulator, physical mass m=−t and unmodified signed partition Z(t)=Tr T_t^N>0. This is not the #161 comparison measure. The [#161 transfer proof, frozen 47d2c5de](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47d2c5de6e57f84328261c47aefac4ae17a6a7fb/n1/research/team_20261124/c14/negative_mass_spectrum/reduction.md#L3-L38) identifies the true original Fock middle factor at b_t=1−t+W_sp and the physical projection; the mass deformation changes b_t only. See also [local mass insertion](c14_signed_local_mass_insertion.md) for its fixed coherent-overlap derivative.

**Actual restricted probes.** Let O be a bounded, mass-independent gauge-invariant self-adjoint spatial-slice multiplication on the physical transfer Hilbert space, e.g. a prescribed spatial smooth test smearing bounded spatial Wilson loops. Insert it at a seam between T_t factors. N(O,t)=Tr(O T_t^N) then denotes the signed unnormalized coefficient and C_t=N(O,t)/Z(t). This particular class is genuinely supported by the thermal construction; an arbitrary retained fermion coefficient is not identified with a mass-independent bounded O. In that case an actual transfer insertion representation and its contact terms are additional obligations.

Let A_t be the bounded positive form factor of −∂_t T_t=T_t^(1/2) A_t T_t^(1/2). The hole representation gives 0≤A_t≤6N³/(1−t) by summing the original single-site derivatives, even if T_t has zero in its spectrum. Write ρ=T_t^N/Z(t), O_c=O−Tr(ρO), A_c=A_t−Tr(ρA_t). For θ_j=(j+1/2)/N, the trace product rule and centering give the exact original centered derivative

    (∂_t N(O,t) − C_t ∂_t Z(t))/Z(t)
      = −Σ_(j=0,...,N−1) Tr(O_c ρ^θ_j A_c ρ^(1−θ_j)) .          (1)

The factor Z is exactly the signed physical trace, not Z_* or an absolute Pfaffian integral. For a gauge insertion whose transfer realization has a mass derivative, add Tr(ρ ∂_t O) to (1); the current bound does not certify that omitted term for general sources. This realizes the mass direction without differentiating B=2uP in #161, whose low spectral projector is merely Borel.

**Projected spectral response.** Thermal and spatial translations preserve A_t and ρ (the sign seam is equivalent under the original spin-variable change). Spatially averaging O has no effect on (1), so a pure nonzero spatial Fourier mode has exactly zero signed response. For the zero-spatial-momentum sector, diagonalize ρ and use the positive thermal midpoint kernel

    K_N(p,q) = (1/N) Σ_j p^θ_j q^(1−θ_j)
             = (p−q)/[2N sinh(log(p/q)/(2N))]       (p,q>0,p≠q).

It is continuous with K_N(p,p)=p and K_N(p,0)=0; all half-powers in (1) enforce the latter. The exponent interpoland is convex, so the midpoint average is no larger than its integral, the logarithmic mean, no larger than (p+q)/2. These establish a finite trace dominated by usual centered second moments and make truncation legitimate. Define for a centered operator X the physical susceptibility

    χ_t(X) = N Σ_ab K_N(p_a,p_b) |X_ab|².

Weighted Cauchy–Schwarz in the physical spectrum yields the exact useful sufficient bound

    |C_b−C_a| ≤ ∫_a^b √[χ_t(O_c) χ_t(A_c)] dt.                 (2)

For an averaged local O, the noncentered extensive scalar part of the hole derivative never contributes; no supremum of spatial low-mode ranks is present. Equation (2) is an explicit positive majorant; if it grows this would not rule out cancellation in the original cross susceptibility in (1).

**Remaining actual estimate.** Since A_c is the centered derivative of the sum over spatial sites, χ_t(A_c) is a signed thermal zero-momentum susceptibility: it is precisely the thermal midpoint sum of connected pairs of **one-slice relative insertion operators** over j and over both spatial indices. It is not the variance of an unsigned trace of an inverse Dirac matrix. Translation gives a spatial-volume N³ times a relative-space/time sum. Individual local bounds do not bound that sum. For a physically normalized spatial average O=(1/N³)Σ_x O_x, translation gives χ_t(O_c)=N^(−3) times its respective relative-space/time sum. Call these two relative sums L_A and L_O (defined with complex conjugations as in χ, nonnegative as total sums). Thus the factors N³ and N^(−3) cancel **exactly** in (2); the target is ∫√(L_A L_O) dt, not ∫ N⁴ dt. Smearing with nonconstant but bounded normalized weights reduces to its spatial mean for (1). Physical rescaling of an observable by a power of a must also be paid in L_O; (2) does not bound arbitrary rescaled local fields.

The published uniform radius-two #161 bound gives none of these integrated susceptibility estimates on a putative physical additive mass band t=Θ(g²) and g²≈1/log N. Its auxiliary replacement instead pays a rank supremum per slice and exp[C(Nu+N⁴u^(5/2))]; it gives no summability/clustering or density-of-states control for (2) on that band. Needed next: prove cutoff-uniform upper bounds (or sufficient growth with the inverse mass window) on the actual relative-space/time centered susceptibility product, or bound the cross moment directly, with the original thermal spectral kernel and the physical projection. This does not solve the full C14 radius-two absolute norm even if shown for signed gauge averages; in particular the vacuum coefficient's gauge-before-integration absolute value is a separate sign-sector bound.
