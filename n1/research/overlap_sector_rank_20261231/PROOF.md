# Why one sector Gram limit suffices

## 1. Construct the decomposition before counting fields

[`facts_before_scaling`](SfrLattice.lean) supplies lattice facts and a
nonempty selection type. [`without_mixture_scaling`](SfrOpen.lean) chooses
the reconstructed mixtures, obtains charges and stress, and establishes
vacuum energy zero. It uses [`LatticeOpen.chargesAct`](../lattice_gap_open_20261230/LatticeOpen/Act.lean)
and [`LatticeOpen.square_of_frame`](../lattice_gap_open_20261230/LatticeOpen/Final.lean#L129)
on the same chosen theories. The latter passes through
[`Recon.squareNotClosed`](../reconstruction_leaves_20261230/Recon/Proof/SquareNotClosed.lean).
As in that upstream argument, a physical proof of the frame must avoid
assuming the curl identity for which nonclosure is a premise.

At a fixed selection, [`sector_bound`](SfrNull.lean) first obtains
a central probability and uses the [charged decomposition](../overlap_reconstructed_sectors_20261230/PsgCharge.lean).
This needs the field and dynamical laws but no prior null-field bound.
It is important that the law in
[`SectorFreeLimit`](../lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L427)
applies to this decomposition.

[Li Botao and OpenAI Codex GPT-6's independent proof in #2093](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/934f9f053bfc2cb90c4a4ccff87d719accc0d0b9/n1/research/mass_gap_u18_two_thresholds_20261230/SectorGap/UVNull.lean#L20)
uses `Disintegration` and the programme laws for the same rank bound.
The two arguments remove **one** input in total. Here
[`sector_bound`](SfrNull.lean) constructs a charged decomposition from
the reconstructed field and dynamical data. The [comparison](SfrCompare.lean)
is with the pinned lists before that reduction. A downstream package
using a list that already omits mixture scaling gets no further
decrement from this argument.

## 2. Transfer the rank

The [rank argument](SfrNull.lean#L28) only needs a point in the
full-measure set given by the sector hypothesis. Such a point exists
because the measure is a probability. No atomicity or measurable
choice of points across different selections is needed.

At dimension cutoff `n` consider the kernel of the original mixture
reading restricted to `Label.dim n`. For each scale `q` and each first
argument `W` of the Gram matrix, the field vectors in the chosen sector
give a linear functional of the second argument `V`. If `T q V` lies
in the mixture kernel, its readout is zero before the field acts.
Consequently every term of the functional vanishes. The Gram convergence
passes these tests to `Γ W V`. Vanishing for all `W` gives vanishing at
`W = V`, and the sector hypothesis puts `V` in `freeNull`.

The native [rank lemma](../lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L440)
now bounds the dimension of the mixture kernel by the free null
dimension. It needs no inverse to the changing normalizations `T q`.
Averaging the sector limits or interchanging a limit with a central
integral would need separate justification. This proof does neither.

[`all_sectors`](SfrAll.lean) then uses the field equations in the
opposite direction and obtains the sector field laws. The result
[`AllSectors`](SfrData.lean) includes the strong limit and report
certificates for **every** selection and **every** central resolution
of the chosen theory. [`native_certificates`](AeoOpen.lean) gives the
corresponding all-model result with the original inputs, including
the mixture limit. [The two interval proofs](SfrEnd.lean) retain the
original quantifiers on the further thinnings.

## 3. An alternative to a physical field-equation input

For every cutoff the rank-nullity identity for the selected readout and
the frame isomorphism give

~~~text
freeM.d n + dim(null G ∩ Label.dim n) = dim(Label.dim n).
~~~

Here `null G` denotes the kernel for the selected point functions.
[`fixed_sizes`](RnkSize.lean) transports this identity along the
kernel and dimension identifications in the actual reconstructed model.
Once the sector bound holds, the missing inequality is equivalent to
replacing `null G` in that equality by `freeNull`. This uses at least
one selection in the direction from field equations to numerical ranks.

[`FreeIndependent`](RnkClaim.lean) asks for a linear lift of the free
coordinate space into the labels at each cutoff, injective modulo
`freeNull`. [`FreeReadings`](RnkTest.lean) instead gives a lift,
a basis, finitely many free smooth Grassmann-valued evaluations followed
by scalar linear functionals, and a left inverse for their matrix on
that basis. All these choices can depend on the cutoff. Finite
dimensionality and separation of vectors by the algebraic dual prove
the two tests equivalent in [the matrix argument](RnkMatrix.lean).
The evaluations use the full covariant derivatives in the native
[definition](../lattice_gap_statement_20261229/LatticeGap/Fields.lean#L149).
No independent-gauge or low-weight numerical count is used.

## 4. Input and dependency checks

The type of [each new root](SfrTargets.lean) spells out the full data.
The forward implication from the existing lists is checked by Lean.
The following optional inspection can be saved outside the package
as `Count.lean` and run with `lean -j1 --trust=0 Count.lean` and the
same libraries and compiled project on `LEAN_PATH`. It checks the
flattened field names and order. The field-equation alternative is
visible in the type of `SectorInputs.fieldEquations`.

~~~lean
import SfrEnd
open Lean Elab Command in
elab "#compare_inputs" : command => do
  let env ← getEnv
  let fields := fun n => (getStructureFieldsFlattened env n (includeSubobjectFields := false)).toList
  let family := fields ``LatticeDag.Energy.FamilyEstimates
  unless family.length == 8 do throwError "family fields {family}"
  for (old, new, k) in [(``LatticeOpen.CommonLeaves, ``SourcedLimits.SectorInputs, 24),
      (``LatticeOpen.OpenLeaves, ``SourcedLimits.Regulated, 26),
      (``LatticeOpen.MasslessLeaves, ``SourcedLimits.ZeroMass, 25)] do
    let lhs := fields old
    let rhs := fields new
    unless lhs.length == k && (lhs.erase `freeLimitLevel) == rhs && rhs.length + 1 == lhs.length &&
      !rhs.contains `squareNotClosed && rhs.contains `sectorFreeLimit && rhs.contains `fieldEquations && !rhs.contains `freeLimitLevel do
      throwError "fields differ {old} {lhs} {new} {rhs}"
    logInfo m!"PASS family={family.length} {old}={lhs.length} {new}={rhs.length} {rhs}"

#compare_inputs
~~~

The proof dependency traversal, following types and bodies, reached
`SectorFreeLimit`, `ShortDistanceFrame`, `chargesAct`, `square_of_frame`,
`Recon.squareNotClosed`, `charged`, `null_from_sectors` and `sector_bound`
from each of `without_mixture_scaling`, `sector_interval` and
`zero_sector_interval`. None of those three paths used `FreeLimitLevel`,
`FreeLimit`, `freeLimit_of_level`, `null_bound`, `null_bound_level`,
`nullFields_of_leaves` or either original `LatticeOpen.final_of_*`
theorem. The reference proofs [on the old lists](AeoEnd.lean) do
use `FreeLimitLevel`. The comparison concerns theorem dependencies,
even though both routes are imported into one kernel check.

## 5. Attribution

The lattice definitions, DAG, reconstruction leaves and open lists
come from Hope7Happiness and Claude Opus 5.6 on
[#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
The exact sources include the new square argument at `aead1067a` and
its integration at `01493a3eb`. The three weaker forms of the family
estimates in the upstream [open list](../lattice_gap_open_20261230/README.md)
are separate from the rank reduction here. Li Botao and OpenAI Codex
GPT-6 already prove conditional massless and interacting-sector results
in [#2057](../mass_gap_u19_physical_sector_20261230/Root.lean). The central
reconstruction and residual regulator extension used here were submitted
in #2087 and integrated in #2096. This package contributes the sector
rank argument, its application to the two interval proofs and the
finite free-field equivalences.
