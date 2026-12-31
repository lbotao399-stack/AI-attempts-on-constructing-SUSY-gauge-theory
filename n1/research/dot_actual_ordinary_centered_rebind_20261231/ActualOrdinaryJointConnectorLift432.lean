import ActualOrdinaryJointCenteredStraightFromActual432
import ActualFirstPhysicalCoverRectangle432

/-! Literal same actual ordinary physical connector start =
standard centered cell root + actual ordered J-fold offset lift.
No nearest representative or new sample. Reuse exact signed
native/physical path map and true canonical lifted net only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOrdinaryNativeRootCentered432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(y:Paper.Lattice M):
    actualStationaryNativeCenterEquiv N step.L cutF
      (actualOrdinaryNativeRoot step hNM cutC y)=actualSmoothRoot step.L y:=by
  unfold actualOrdinaryNativeRoot
  let z:= (siteEquiv M cutC).symm (y+actualCenteredCoarseShift M cutC)
  change actualCenteredFineCoord N step.L cutF
    (siteEquiv N cutF (fineCenter step.L step.hL hNM z))=_
  rw [actualCenteredRootFromNative N M step.L step.hL hNM cutF cutC]
  congr 1
  dsimp [z,actualCenteredCoarseCoord]
  rw [Equiv.apply_symm_apply,add_sub_cancel_right]

theorem actualOrdinaryConnectorStartLift432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (b:ActualStationaryLink M)(d:ActualFirstVariableOffsetChoice step.L step.J):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointConnectorStart432 step data cutF b d=
      actualPhysicalCoverPoint432 (actualSmoothRoot step.L b.1)
        (actualFirstVariableOffset step.L step.J d):=by
  dsimp [actualOrdinaryJointConnectorStart432,actualOrdinaryPredictorDataFromPatches,
    actualOrderedFrameTable]
  rw [actualStationaryNativeCenter_route,actualPhysicalCanonicalEndCover432,
    actualOrdinaryNativeRootCentered432]
  congr 1
  exact actualOrdinaryBondRosterFromLifts_left step.L step.J b.2 r0 r0 lift lift hcover hcover d

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryConnectorStartLift432
