# Field values in a mixed vacuum

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and checks.
The ambient field language is [GoT](../gap_of_theory_20261227/README.md) by Hope7Happiness and Claude Opus 5.6.

[Schedule and sectors, Values and Theorem 4(a)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L129-L142)
and [its proof](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L414-L424)
are the source. Its blob is 6796a9758621aeedf3eb7ae0f3dc992f681d19de.

## Result

Let $E$ be the orthogonal projection onto all translation-invariant vectors.
[SectorValue.values_unique](VaUnique.lean) constructs the unique complex-linear
map $V\mapsto z_V$ into bounded operators on the full Hilbert space satisfying
$$ E\varphi_V(h)E=\left(\int h\right)z_V $$
for every Schwartz test. The identity determines $z_V$ from any test of unit integral.
It requires only translation covariance and a Schwartz seminorm bound on fixed
vectors. [SectorValue.on_fixed](VaEnergy.lean) derives that bound from polynomial
energy estimates since the time generator vanishes on fixed vectors.
[SectorValue.norm_control](VaCompress.lean) retains the same constants,
$|\int h|\,\|z_V\|\le C \max_{(k,n)\in s} p_{k,n}(h)$. For each finite-dimensional
normed coordinate system on a dimension subspace,
[SectorValue.dimension](VaDimension.lean) gives a single constant times the norm
of the coordinates.

[SectorValue.algebra](VaAlgebra.lean) puts $z_V$ in the invariant corner and gives
$z_{V^*}=z_V^*$, vanishing on odd labels and a unique norm-preserving lift.
Here we use [Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean) and
[Graded](../overlap_mixed_abelian_20261230/AmLocality.lean), including the forward
spectrum, a translation-invariant cyclic vector, field adjoints, translation
covariance, the grading action and spacelike graded locality.
[SectorValue.derivative](VaDerivative.lean) kills all derivative labels using the
field derivative rule. [SectorValue.variation](VaVariations.lean) kills both
charge variations using formal charge adjoints, annihilation of fixed vectors
and variation of compactly smeared fields. [SectorValue.rotation](VaInvariant.lean)
proves invariance under the full complexified group and vanishing on nonscalar
labels using field covariance and polynomial spin representations.
[SectorValue.values](VaEnd.lean) collects these conclusions.

## Argument and scope

Apply the [GoT invariant functional argument](../gap_of_theory_20261227/GoT/Proof/VacuumValue.lean)
to [each pair of fixed vectors](VaIntegral.lean). A compact real test of unit
integral allows the [invariant lift](../overlap_invariant_lift_20261230/VcStatements.lean)
to apply to the resulting bounded coefficients.
The [Lorentz change of variables](VaJacobian.lean) has trivial Jacobian character.
Fixed vectors stay in the fixed space under the Lorentz group, so unitarity
[bounds the entire real orbit](VaLorentz.lean) of every coefficient by
$\|w\|\,\|z_V\|\,\|v\|$. In the four-shear coordinates of GoT RealFormDense,
a polynomial bounded on real lines is constant. [Extending the constant](VaRealForm.lean)
to complex coordinates removes any need to assume Lorentz invariance of the individual vectors.

[Inputs](VaClaim.lean), [additional rules](VaRules.lean) and the [combined statement](VaTarget.lean)
are independent of the proof modules. The 21 modules contain
[56 declarations](declarations.tsv), 37 theorems, 17 definitions and 2 structures.
Lean 4.19.0 checked every module at trust level zero. Each declaration's axiom
report contains only propext, Classical.choice and Quot.sound. These conditional
continuum results require no vacuum uniqueness. The operator norm bounds precede
disintegration. Identifying them with almost-everywhere bounds on scalar fibers,
constructing the continuum theory and assessing its score are separate tasks.
