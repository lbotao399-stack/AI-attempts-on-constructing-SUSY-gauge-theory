import ActualFlagshipBareJointPhysicalPairMatrix432
import ActualOrdinaryJointCompletionGauge432

/-! Actual flagship ordinary-only completed Hessian gauge
identity. Genuine bare inherited ell, actual signed physical
curvature and true normalized centered noise all on same data. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFlagshipBareJointPositiveRowsGauge432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (u:ActualJointGaugeSite432 N→ℝ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualFlagshipBareJointPositiveRow432 steps step row data cutF read
      (actualOrdinaryJointRtot432 step data cutF read u)=0:=by
  dsimp
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  funext r
  rcases r with ⟨h,p⟩|b
  · rcases p with p|p
    · simp [actualFlagshipBareJointPositiveRow432,actualOrdinaryJointRtot432,
        actualOrdinarySignedRfine432,actualOrdinaryStationaryF1Gauge432]
    · simp [actualFlagshipBareJointPositiveRow432,actualOrdinaryJointRtot432,
        actualOrdinarySignedRfine432,actualOrdinaryStationaryF1Gauge432,actualFlagshipBareEll0432]
  · unfold actualFlagshipBareJointPositiveRow432
    rw [actualOrdinaryJointZGaugeFromActual432 step hNM cutC cutF lift r0 σ hcover read]
    simp

theorem actualFlagshipBareJointqGauge432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hAbs:ActualFlagshipBareEllCoverAbs432 steps row)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualFlagshipBareJointq432 steps step row data cutF read*
      actualOrdinaryJointRTotMatrix432 step data cutF read=0:=by
  dsimp
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  let L:=actualFlagshipBareJointPhysicalColumns432 steps step row data cutF read
  let R:=actualOrdinaryJointRTotMatrix432 step data cutF read
  have hLR:L*R=0:=by
    ext i j
    change (L *ᵥ actualOrdinaryJointRtot432 step data cutF read
      (actualJointPhysicalUnit432 j)) i=0
    unfold L
    rw [actualFlagshipBareJointColumnsMulVec432 steps step row hAbs hNM
      cutC cutF lift r0 σ hcover read,
      actualFlagshipBareJointPositiveRowsGauge432 steps step row hNM
        cutC cutF lift r0 σ hcover read]
    rfl
  change (Lᵀ*L)*R=0
  rw [Matrix.mul_assoc,hLR,Matrix.mul_zero]

theorem actualFlagshipBareJointCompletedQGauge432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hAbs:ActualFlagshipBareEllCoverAbs432 steps row)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualFlagshipBareJointCompletedQ432 steps step row data cutF read*
      actualOrdinaryJointRTotMatrix432 step data cutF read=
      (actualOrdinaryJointCompletionL432 step data cutF read)ᵀ*
        actualOrdinaryJointSiteG432 (N:=N) step:=by
  dsimp only
  unfold actualFlagshipBareJointCompletedQ432
  rw [Matrix.add_mul,actualFlagshipBareJointqGauge432 steps step row hAbs hNM
    cutC cutF lift r0 σ hcover read,Matrix.zero_add,Matrix.mul_assoc,
    actualOrdinaryJointCompletionGaugeFromActual432 step hNM cutC cutF lift r0 σ hcover hroot read]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareJointCompletedQGauge432
