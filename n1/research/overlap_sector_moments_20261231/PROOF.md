# From mixed Gram entries to almost every sector

## What is averaged

Fix a decomposition D of a theory T and write Ω for its vacuum.
[The statement](HspClaim.lean) uses the original
[admissible smearing](../overlap_reconstructed_sectors_20261230/AvgClaim.lean).
If v is the mixed vector, w(a) its sector vector and
z(a) = ⟨Ω(a), w(a)⟩, then for any Schwartz f of integral one,

    E z = c = ⟨Ω, v⟩
    E |z - c|² ≤ ‖smear(U, f) (v - c Ω)‖².

[The proof](HspBound.lean) needs the field laws and `Decomposes D`.
No uniqueness of the mixed vacuum is used. The mean is the pairing
with the empty word. [Subtract it](HspCenter.lean) on both sides of
a sequence of compact packet approximations. The vacuum is invariant
and [smearing preserves its matrix element](HspShift.lean).
In each good sector Cauchy–Schwarz bounds the squared reading by the
squared norm of the smeared vector. For **compact packets** the mean
of this squared norm agrees exactly with the mixed squared norm by
`average_smear` and `smear_square`. [Fatou](HspFatou.lean) gives the
upper bound after passage to arbitrary Schwartz smears. No equality
in this last passage is needed.

[For a whole profile list](HgmClaim.lean) put

    Y(W,V) = ∑ⱼ φ(W,hⱼ)* φ(V,hⱼ) Ω
    G(W,V) = ∑ⱼ ⟨φ(W,hⱼ) Ω, φ(V,hⱼ) Ω⟩.

[The adjoint law](HgmPair.lean) identifies G with ⟨Ω,Y⟩, both in
the mixture and almost everywhere. [Joint smearing](HgmWord.lean)
uses the Schwartz product of the tests in a word. [Finite sums](HgmSum.lean)
preserve the simultaneous compact approximation. This proves the
[Gram bound](HgmEnd.lean) for Y itself. Bounding each summand
separately would lose the cross terms.

## Order of the limits

Take a filtered basis e and write L(q) for the normalized labels.
The readings have first argument L(q)eᵢ and second argument L(q)eⱼ.
Let r(q) be the positive scale and choose an admissible heat kernel κ.
The [four point observable](HdtClaim.lean) is

    F(k,q) = ‖smear(U, κ((k+1)r(q))) Yᵢⱼ(q)‖².

The heat kernel has integral one. [Orthogonality](HdcProj.lean)
identifies the centered upper bound with F(k,q) minus |Gᵢⱼ(q)|².
Assume Gᵢⱼ(q) tends to Aᵢⱼ, F(k,q) tends to B(k) for each fixed k,
and B(k) tends to |Aᵢⱼ|². Given a tolerance, [first fix k](HdtEnd.lean)
so that B(k) lies below |Aᵢⱼ|² plus that tolerance. The strict
inequality then holds for the difference at all sufficiently large q.
This produces [SmallVariance](HcnClaim.lean) without exchanging the
limits or assuming a rate, a sector heat estimate or uniformity in k.

## One subsequence for all labels

[Each squared error](HcnError.lean) has mean tending to zero.
[Sum the finite basis table](HsqFinite.lean) before applying
[convergence in measure](HsqMean.lean) to obtain one strictly
increasing subsequence. Each entry is controlled by that sum.
[Sesquilinear expansion](HbsEnd.lean) then gives simultaneous convergence
for **all** pairs, including the conjugation of the first coefficient.
This avoids an intersection of uncountably many full-measure sets.

[The resulting subsequence](HcnEnd.lean) can depend on D and the
filtration level n. [The rescaled maps](HscSub.lean) retain the very
same constants in `CanonicalSize`. [Intersect over n](HscEnd.lean)
and use the diagonal implication for the limiting form. The original
`SectorFreeLimit` asks for the Gram sum in the order W,V for Γ(W,V).
The [final proof](HmtEnd.lean) uses this order.

## Return to the construction

[The comparison of inputs](HrtData.lean) retains every common field
from [#2161](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2161)
and substitutes the mixed estimates for the one-selection column
test. These are two different sufficient criteria. Here **every**
candidate reconstruction and every selection on its zero-energy
branch is covered. [The return proof](HrtReturn.lean) first recovers
the common lattice facts from the grid and the common data. It then
obtains the field laws by `builtLattice` and restores the original
sector leaf. There is no appeal to a prior sector limit to establish
these facts.

[The interval statements](HrtTargets.lean) use the same coupling cut
and scalar estimates as [#2152](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2152).
In [the regulated case](HrtEnd.lean) one still needs the mass comparison
and contact law. The strict case uses the lower contact identity and
the exact massless trajectory. Counting the eight family fields once
and the flattened programme fields separately still gives 30 in the
strict case and 31 in the regulated case. This is a change of hypotheses
at one position, with no reduction in the count. The totals do not
measure proof completion.

## Verification

[The verifier](moments.py) extends [the selected-column verifier](../overlap_selected_columns_20261231/selected.py).
The 30 additions contain 69 checked declarations and 12 exact theorem
type checks. There are 4,516 project modules and a separate closure
of 3,222 statement and support modules. Replay permits only `propext`,
`Classical.choice` and `Quot.sound`. The following comparison operates
on Lean's flattened structure fields after importing the final result.

~~~lean
import HrtEnd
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
    let moment := if k == 22 then ``SectorMoments.MomentInputs else
      if k == 23 then ``SectorMoments.MomentZeroMass else ``SectorMoments.MomentRegulated
    let mt := fields moment
    unless mt == st.map (fun n => if n == `oneTest then `moments else n) do
      throwError "unexpected inputs {mt}"
    logInfo m!"mixture fields {moment} {mt}"
    logInfo m!"one table {selected} {st}"
    logInfo m!"PASS family={family.length} {old}={lhs.length} {mid}={fixed.length} {new}={rhs.length} quarter={quarter} {rhs}"

#compare_inputs
~~~

## Sources

The lattice statements, sector nodes, reconstruction and scalar and
quarter-turn results are by Hope7Happiness and Claude Opus 5.6 on #1686.
The [Schwartz kernel package](../schwartz_kernel_20261230/README.md)
credits Claude Opus 5.6. The [reconstruction and packet estimates](../overlap_reconstructed_sectors_20261230/README.md)
were contributed in [#2087](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2087)
via [#2096](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2096).
See [the previous proof guide](../overlap_selected_columns_20261231/PROOF.md)
for the related rank arguments, including the contributions of
Li Botao and OpenAI Codex GPT-6 as well as [#2144](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2144).

[Packet 107](../native_referee_source_packet107_20261230/OriginalActualShortChargedCombined851.lean)
contains a related scalar squeeze under a projection bound, two limits
and an outer heat limit. Here the bound is proved for the original
`Decomposes` and real-time `field` data. We carry it through the finite
table and the prescribed canonical scales to the native sector leaf
and both interval statements. The physical scaling limits remain inputs.
