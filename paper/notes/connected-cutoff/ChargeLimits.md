# Supercharges on the Wightman field domain

[ChargeSequence](ChargeSequence.lean) constructs an actual sequence for
the definition in [Paper.Target](../../../formal/overlay/Paper/Target.lean).
Its time support satisfies $|x_3|\le 2$. For $i=0,1,2$ the spatial
support satisfies $|x_i|\le 2(R+1)$, and the spatial factor is one
throughout the cube $|x_i|\le R+1$. This also makes uniqueness of
the weak charge at fixed current coefficients meaningful.

For any two allowed sequences with the same time profile,
[ChargeLocalization](ChargeLocalization.lean) places the support of
their difference spacelike to any prescribed compact set once both
radii are large. [ChargeCommutator](ChargeCommutator.lean) then gives
exact equality of the graded commutators on each compactly supported
word. [ChargeWordLimit](ChargeWordLimit.lean) transfers weak vanishing
on the vacuum to a limit on such words.

## Passing the algebra to the full domain

The main reduction is [charge_algebra_from_weak](WeakWard.lean).
It assumes a Wightman theory, adjoint and covariant charge maps, the
weak limit of the current for one real admissible sequence on the
domain, and the two regulated Ward limits between individual compact
words. It proves the joint graph core and both weak anticommutator
identities on the entire field domain.

1. [WordContinuity](WordContinuity.lean) derives strong continuity in
   each test slot. [WordDensity](WordDensity.lean) proves density in
   Hilbert norm and the joint momentum graph norm. Translation
   invariance of the compact word span is essential to the latter.
2. The charge and its adjoint annihilate the vacuum by covariance
   and uniqueness. Locality puts their values on compact words back
   in the domain. [NestedWeak](NestedWeak.lean) takes the inner radius
   to infinity at a fixed outer radius, moves the remaining regulator
   by adjointness, and then takes the outer limit. The proof never
   multiplies two weak limits.
3. On the compact word span the diagonal mixed identity controls
   both charge norms by the momentum form.
   [ChargeDensity](ChargeDensity.lean) uses this bound and adjointness
   to upgrade momentum graph density to simultaneous graph density.
   [ChargeGraph](ChargeGraph.lean) extends both identities by continuity
   of the forms along this approximation.

The result does not require strong convergence of the approximating
currents or invariance of the whole domain under the charges.
[ChargeWords](ChargeWords.lean) gives a separate route if a strong
limit for one time profile is available. Neither proof constructs the
original Wightman theory, the charge maps or the physical regulated
Ward limits. One sequence alone does not establish the universal
charge-limit clause of the target.
