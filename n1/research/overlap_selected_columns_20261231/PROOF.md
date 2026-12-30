# Proof and audit guide

## A finite test at a fixed resolution

Work with [one central measure](OnecClaim.lean) and the original
filtered labels. At weight n let D be `Label.dim n`, N the free null
space intersected with D, and r = dim D − dim N. Set U = ℂʳ. Choose
a linear map L from U to D, with no rank assumption. On a fixed basis
of U × ℂ test the columns

~~~text
(w,c) ↦ (M.read (L w), c).
~~~

The extra scalar coordinate matters. Testing only the first component
could miss a nonzero field acting as a multiple of the identity. For
each target coefficient of w and accuracy 1/(k+1), use the original
[Report](../overlap_reconstructed_sectors_20261230/MnuReport.lean).
Here is its quantifier order.

1. Fix a countable dictionary of [compact samples](../overlap_reconstructed_sectors_20261230/RowClaim.lean)
   for all weights. Choose L at each weight before the accuracy and
   exceptional mass are specified.
2. Given a coefficient, accuracy and positive exceptional mass, choose
   a finite menu of finite weighted sums of dictionary readings.
3. At arbitrarily fine common resolutions, the total mass of cells
   where every menu item fails must be below the exceptional mass.
   The successful item may depend on the cell and must handle the whole
   basis at once. A reading uses the mixture field and the central
   projection of the cell. Both the target and the tolerance are scaled
   by the cell mass.

This uses only finitely many readings per menu. There is no single
resolution, menu or weight cutoff that decides the infinite condition.

## From the table to the fields

[Cell differentiation](SmpPoint.lean) recovers, for almost every
fibre, arbitrarily accurate coefficient functionals on the fixed basis.
All approximants vanish on a vector annihilated by the rows. Finite
linear extension carries those zeroes to each target functional.
Consequently the coefficient w vanishes, including in the presence of
a scalar c. Countably many weights can be handled on the same set of
full measure. The argument includes a zero-dimensional coefficient space.

[Rank-nullity](SmpRank.lean) for the map on D says that the desired
nullity bound on M is equivalent to r ≤ dim M.T.dim(n). The opposite
inequality follows from the frame dimension and the all-weight lower
bound on r in [#2128](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2128). This direction is
essential. The input table does not assume that r equals the free
model count.

[One good fibre](SmpSpan.lean) already forces injectivity of the
coefficient map to the mixture fields. Such a fibre exists because
the central measure is a probability. The two inequalities give
surjectivity. For almost every fibre this extends the test to every
filtered field. [Exhaustion](SmpLower.lean) gives separation on the
full space.

Conversely, the nullity bound and the frame give equality of dimensions.
[Lift a linear equivalence](SmpMap.lean) through the surjection from D.
[The finite menu construction](SmpUpper.lean) applies to the
coefficient functionals of its inverse. Finally [the limit itself](SmpEnd.lean)
implies the required bound through the native `IsLatticeLimit.null`
clause since `asVacua` uses the same reading in every fibre.

## Selection and interval

[The common lattice facts](DmtFacts.lean), [choice of models](DmtModels.lean)
and [dynamics](DmtDynamics.lean) precede the test. They make no use of
sector scaling. The original quarter-turn and frame arguments still
supply the current-spin condition. [The selected limit](OnecGrid.lean)
gives both the exact free ranks and a good grid.
[The direct construction](DmtChosen.lean) does not invoke the
[comparison proof](DmtLegacy.lean). That proof uses the older
`SectorFreeLimit` to obtain the tests in every selection and measure.

[The interval proofs](DmtEnd.lean) compose the actual selected indices
with the two prior restrictions. The strict case uses exact vanishing
of the mass on that trajectory. The regulated case keeps the massless
equality under retuning. Both use the same longer input interval and
the same cut as [#2152](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2152).

## Verification and attribution

[The verifier](selected.py) extends [the frame verifier](../overlap_frame_columns_20261231/frame.py).
Its 47 additional declaration checks in 18 modules include nine exact
theorem types. The project closure has 4,486 modules with 3,213 statement
and support modules. The inherited kernel checks allow only `propext`,
`Classical.choice` and `Quot.sound`. The following comparison checks the
flattened Lean data on the two routes.

~~~lean
import DmtEnd
open Lean Elab Command in
elab "#compare_inputs" : command => do
  let env ← getEnv
  let fields := fun n => (getStructureFieldsFlattened env n (includeSubobjectFields := false)).toList
  let family := fields ``Recon.ScalarEstimates
  unless family.length == 8 && family.contains `scalar do throwError "family {family}"
  let quarter := fields ``Recon.Quarter.QuarterConditions
  unless quarter == [`maps,`current] do throwError "quarter {quarter}"
  for (old, mid, new, k) in [(``LinearJets.JetInputs, ``FrameRotation.FixedInputs, ``FrameRotation.TurnInputs, 22),
      (``LinearJets.JetRegulated, ``FrameRotation.FixedRegulated, ``FrameRotation.TurnRegulated, 24),
      (``LinearJets.JetZeroMass, ``FrameRotation.FixedZeroMass, ``FrameRotation.TurnZeroMass, 23)] do
    let lhs := fields old
    let fixed := fields mid
    let rhs := fields new
    let a := lhs.map fun n => if n == `shortDistanceFrame then `fixedFrame else n
    let b := (a.erase `currentSpinHalf).map fun n => if n == `rotationsOnLabels then `latticeRotations else n
    unless lhs.length == k && fixed == a && rhs == b && rhs.length + 1 == k &&
        rhs.contains `sectorFreeLimit && rhs.contains `fixedFrame && rhs.contains `latticeRotations &&
        !rhs.contains `fieldEquations && !rhs.contains `freeLimitLevel do
      throwError "fields differ {old} {lhs} {mid} {fixed} {new} {rhs}"
    let selected := if k == 22 then ``SectorTests.TestedInputs else
      if k == 23 then ``SectorTests.TestedZeroMass else ``SectorTests.TestedRegulated
    let st := fields selected
    let core := fields ``SectorTests.CommonInputs
    unless st == core ++ [`oneTest] ++ (rhs.drop 21) && st.length == rhs.length &&
        core == (fields ``FrameRotation.TurnInputs).erase `sectorFreeLimit do
      throwError "bad test {st}"
    logInfo m!"one table {selected} {st}"
    logInfo m!"PASS family={family.length} {old}={lhs.length} {mid}={fixed.length} {new}={rhs.length} quarter={quarter} {rhs}"

#compare_inputs
~~~

The lattice statements, DAG, native leaves and the scalar and quarter-turn
results are work of Hope7Happiness and Claude Opus 5.6 on #1686.
The report and reconstruction results are from
[#2087](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2087) via [#2096](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2096).
The prior rank and frame work and the independent proofs by Li Botao
and OpenAI Codex GPT-6 are credited in the
[frame proof guide](../overlap_frame_columns_20261231/PROOF.md).
The contribution here is simultaneous rank and scalar testing with
unconstrained label lifts and its use on one selected central measure.
