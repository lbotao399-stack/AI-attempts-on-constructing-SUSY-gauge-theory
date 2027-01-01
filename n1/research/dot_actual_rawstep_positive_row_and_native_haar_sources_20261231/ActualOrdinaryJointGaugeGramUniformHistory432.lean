import ActualOrdinaryJointGaugeGramMatrix432
import ActualHistoryUniformEllTube432
import ActualHistoryUniformRowChoiceProducer432

/-! Concrete physical positive-row receiver, now with the actual
history-generated ell and one stored numerical stage choice.
This removes the independent hEll premise from qR=0 for the
hard-two+ordinary history, NOT from ordinary-only flagship
until its own analytic metric source is specialized. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOrdinaryJointqGaugeFromUniformHistory432
    (J:ℕ)(gaugeHs:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J gaugeHs)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈gaugeHs,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(σfine σout γ3:ℝ)
    (complement:ActualRootBounds)(hσ:0≤σfine)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF):
    let row:=actualHistAdjacentRowConstants432 J step.J κmin σfine σout γ3 complement
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointq432 gaugeHs step row data cutF read*
      actualOrdinaryJointRTotMatrix432 step data cutF read=0:=by
  dsimp only
  let row:=actualHistAdjacentRowConstants432 J step.J κmin σfine σout γ3 complement
  have hRow:ActualHistUniformRowChoice432 J κmin row:=
    actualHistAdjacentRowFineChoice432 J step.J κmin σfine σout γ3 complement hmin hσ
  have hEll:=actualDiagonalHistoryUniformEllCoverAbs432 J gaugeHs hA hJ κmin hmin hκ row hRow
  exact actualOrdinaryJointqGaugeFromActual432 gaugeHs step row hEll hNM cutC cutF lift r0 σ hcover read

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryJointqGaugeFromUniformHistory432
