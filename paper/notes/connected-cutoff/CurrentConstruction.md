# Constructing the supercharges from local current tests

[SuperWard](SuperWard.lean) proves two sufficient conditions in the
conventions of [Paper.Target](../../../formal/overlay/Paper/Target.lean). The first is a
sector theorem. For the second, use the same lattice and the same
probability measure of sectors as in the target, with its cutoff,
scaling, parity, Wightman, interaction and Schwinger matching clauses.
It then suffices to prove the following tests almost surely. There is
no measurability requirement on a choice of charges.

## Physical inputs still needed

In each sector fix a vacuum representative and three complex numbers
\(z,y,w\). [WardInputs](WardAssembly.lean) requires the following.

1. The four-component divergence vanishes against every Schwartz test.
2. On two individual compact words \(v,u\) applied to the vacuum, the
   ordered limit of the mixed regulated product equals
   \(2\sum_\mu\sigma^\mu_{\alpha\beta}\langle v,P_\mu u\rangle\).
   The second radius goes to infinity first.
3. The same ordered limit for the equal-chirality pair is zero.
   Both tests use only the fixed sequence in [ChargeSequence](ChargeSequence.lean).
4. On every single compact word, the squared norm of the finite bilinear
   action defect is at most zero. Here the probe has support in the
   closed unit ball. The cutoff is exactly `chargeSequence 4`.

The [diagonal vacuum estimate](VacuumRate.md) follows from conservation
and the empty-word case of the mixed test for each Weyl component.
It is used internally for every admissible profile.

The input theory need only satisfy the nonzero connected two-point
test of interaction for the sector theorem. The full interaction
conditions are retained in the result for the measure of sectors.

## Construction and domains

* [ChargeCoreAll](ChargeCoreAll.lean) constructs both compact-word
  operators from conservation and this derived vacuum estimate. Local graded commutators stabilize.
  The vacuum estimates use odd locality, packing of separated translates
  and the conserved-current comparison of time profiles.
* [CoreConstruction](CoreConstruction.lean) takes the ordered limits
  by moving a finite regulator across the pairing before passing to
  the next limit. The diagonal mixed identity controls the squared
  norms of the charge and its adjoint together. Momentum graph
  approximation gives Cauchy sequences for the two maps, fixes their
  extensions by density and gives both algebra identities on the
  initial domain. The compact span is a simultaneous graph core.
* [SchwartzConstruction](SchwartzConstruction.lean) establishes weak
  convergence of each adjoint pair on the Schwartz-word domain for every
  admissible profile. [ChargeSchwartz](ChargeSchwartz.lean) cuts the ket
  word at radius \(2n\), with \(n^{20}\le R+1<2^{20}n^{20}\).
  The error paired against the regulator on the fixed bra vanishes by
  rapid approximation and polynomial growth. This step avoids a
  uniform bound on a regulator applied to a moving ket.
* [WordTarget](WordTarget.lean) justifies use of this domain. Restrict
  the fields to the algebraic span of all Schwartz words applied to
  the vacuum. The Hilbert space, Poincaré action, vacuum, analytic
  continuation and Schwinger functionals stay fixed. The Wightman
  and interaction predicates are preserved. [WordReadings](WordReadings.lean)
  transfers each finite Ward reading from the original theory.

## Covariance and action

[ChargeCovariant](ChargeCovariant.lean) proves the universal covariance
lemma from conservation, the weak limit on the single fixed sequence,
adjunction and the vacuum equations. [BoostTensor](BoostTensor.lean)
handles the two gamma products separately. Their contracted time component
has the upper spinor factor \(A^{-1}\) and the normal
\((\Lambda^{-1})^3{}_\mu\).

For a compact test support, its causal hull is covered by a bounded ball
and the regions where the two time coordinates are both above \(2\)
or both below \(-2\). On this hull the transformed time profile minus
the original one is the gradient of a single compactly cut off difference
of time primitives for every sufficiently large radius. Conservation
kills this gradient. The remaining term graded-commutes with each fixed
local field by [TiltedLocal](TiltedLocal.lean). Its vacuum bra limit is
zero. [FluxUnique](FluxUnique.lean) moves each field in a compact bra
through this difference by adjunction and locality. Density gives the
Weyl transformation on the entire domain.

[ActionCriterion](ActionCriterion.lean) turns the last test into the
field transformation. A vanishing coefficient would force the positive
bilinear applied to the vacuum into the joint momentum kernel. Vacuum
uniqueness would then make the connected two-point function vanish,
as proved in [NonzeroAction](NonzeroAction.lean).

These implications leave open the actual continuum construction
and the Ward tests above. None assumes a spectral gap. The comparison
modules do not change the score or the recorded step specifications.
