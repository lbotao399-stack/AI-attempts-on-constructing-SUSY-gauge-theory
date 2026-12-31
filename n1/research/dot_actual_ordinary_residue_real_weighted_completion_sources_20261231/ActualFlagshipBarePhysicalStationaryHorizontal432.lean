import ActualFlagshipBareCompletedWardUniform432
import ActualFlagshipBarePhysicalP3ForceWard432

/-! Actual bare physical P3 force supplies the completed quadratic
horizontal solution. The physical jet coefficient receipts are
still explicit; neither an independently assigned force nor
an assumed numerical Ward transpose is used. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFlagshipBarePhysicalStationaryHorizontal432 {Key:Type}
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hκstep:0<step.κ)(σfine σout γ3:ℝ)
    (complement:ActualRootBounds)(hσ:0≤σfine)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (record:Key→ActualOrdinaryClassicalC3Record N)(B:FirstStationaryPotential M)
    (hDiff:
      let row:=actualBareAdjacentRowConstants432 J step.J κmin σfine σout γ3 complement
      let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
      DifferentiableAt ℝ (fun V:ActualJointTangent432 N M→ℝ=>
        actualFlagshipBareJointP3_432 steps step row data cutF record V B)
        (actualFlagshipBareStationaryTangent432 steps step B))
    (hDirectional:
      let row:=actualBareAdjacentRowConstants432 J step.J κmin σfine σout γ3 complement
      let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
      let V:=actualFlagshipBareStationaryTangent432 steps step B
      ∀u:ActualJointGaugeSite432 N→ℝ,
        HasDerivAt (fun t:ℝ=>actualFlagshipBareJointP3_432 steps step row data cutF record
          (V+t • actualOrdinaryJointRtot432 step data cutF read u) B) 0 0):
    let row:=actualBareAdjacentRowConstants432 J step.J κmin σfine σout γ3 complement
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    let Q:=actualFlagshipBareJointCompletedQ432 steps step row data cutF read
    let f:=actualFlagshipBareJointStationaryForce432 steps step row data cutF record B
    actualOrdinaryJointCompletionL432 step data cutF read *ᵥ (-(Q⁻¹*ᵥ f))=0:=by
  dsimp only
  let row:=actualBareAdjacentRowConstants432 J step.J κmin σfine σout γ3 complement
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  let f:=actualFlagshipBareJointStationaryForce432 steps step row data cutF record B
  have hWard:=actualFlagshipBarePhysicalP3ForceWard432 steps step row data cutF read record B hDiff hDirectional
  exact actualFlagshipBareJointCompletedNegativeHorizontal432 J steps hA hJ κmin hmin hκ
    step hκstep σfine σout γ3 complement hσ hNM cutC cutF lift r0 σ hcover hroot read f hWard

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBarePhysicalStationaryHorizontal432
