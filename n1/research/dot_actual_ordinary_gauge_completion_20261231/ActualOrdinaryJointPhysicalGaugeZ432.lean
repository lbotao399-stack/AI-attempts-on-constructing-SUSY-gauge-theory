import ActualOrdinaryJointConnectorLift432
import ActualOrdinaryJointPhysicalGaugeX432

/-! Actual physical gauge direction cancellation of centered Z1:
the same complete true ordered connector endpoints in the actual
native chart. Uses original fineCenterStraightEnd (periodic wrap)
rather than a guessed Euclidean seam. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
 XuGap.ActualReplicaStraight851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Actual coarse advance in the centered physical chart and true
fine native root connected by exactly L forward stored links. -/
theorem actualOrdinaryNativeRootAdvance432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(y:Paper.Lattice M)(i:Fin 4):
    endSigned (actualOrdinaryNativeRoot step hNM cutC y)
      (List.replicate step.L (.inl i))=
      actualOrdinaryNativeRoot step hNM cutC (y+Paper.unitStep i):=by
  unfold actualOrdinaryNativeRoot
  let z:=(siteEquiv M cutC).symm (y+actualCenteredCoarseShift M cutC)
  change straightEnd (fineCenter step.L step.hL hNM z) i step.L=_
  rw [fineCenterStraightEnd]
  congr 1
  apply (siteEquiv M cutC).injective
  rw [advance_equal]
  dsimp [z]
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  abel

/-- The sampled left and right true native patch members are the
same lifted offset at consecutive physical roots. The straight
connector ends exactly at the right member, with all J-fold
ordered repetitions preserved. -/
theorem actualOrdinaryJointConnectorNativeEnd432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (b:ActualStationaryLink M)(d:ActualFirstVariableOffsetChoice step.L step.J):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    endSigned ((data.patch b.1).site ((data.bonds b).left d))
      (List.replicate step.L (.inl b.2))=
      (data.patch (b.1+Paper.unitStep b.2)).site ((data.bonds b).right d):=by
  dsimp [actualOrdinaryPredictorDataFromPatches,actualOrderedFrameTable]
  have hl:lift ((actualOrdinaryBondRosterFromLifts (n:=N.val) step.L step.J b.2
    r0 r0 lift lift hcover hcover).left d)=actualFirstVariableOffset step.L step.J d:=
    actualOrdinaryBondRosterFromLifts_left step.L step.J b.2 r0 r0 lift lift hcover hcover d
  have hr:lift ((actualOrdinaryBondRosterFromLifts (n:=N.val) step.L step.J b.2
    r0 r0 lift lift hcover hcover).right d)=actualFirstVariableOffset step.L step.J d:=
    actualOrdinaryBondRosterFromLifts_right step.L step.J b.2 r0 r0 lift lift hcover hcover d
  rw [hl,hr,←endSigned_append,←actualOrdinaryNativeRootAdvance432 step hNM cutC b.1 b.2,
    ←endSigned_append]
  apply actualSameLiftEnd
  intro μ
  simp only [List.count_append]
  omega

theorem actualOrdinaryJointStraightGaugeFromActual432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (u:ActualJointGaugeSite432 N→ℝ)(e:ActualStationaryLink M×Fin 3):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointStraightQ1_432 step data cutF (actualOrdinaryJointRfine432 u) e=
      actualOrdinaryJointQbox432 step data cutF read u (e.1.1,e.2)-
      actualOrdinaryJointQbox432 step data cutF read u (e.1.1+Paper.unitStep e.1.2,e.2):=by
  dsimp
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  unfold actualOrdinaryJointStraightQ1_432 actualOrdinaryJointQbox432
  simp_rw [←actualOrdinaryConnectorPathRead432,
    actualOrdinaryRfinePathTelescopes432]
  have hend (d:ActualFirstVariableOffsetChoice step.L step.J):
      actualOccupiedPaperRouteEnd
        (actualOrdinaryJointConnectorStart432 step data cutF e.1 d)
        (List.replicate step.L (.inl e.1.2))=
        actualStationaryNativeCenterEquiv N step.L cutF
          ((data.patch (e.1.1+Paper.unitStep e.1.2)).site
            (actualOrdinaryJointSample432 step data (e.1.1+Paper.unitStep e.1.2) d)):=by
    unfold actualOrdinaryJointConnectorStart432
    rw [←actualStationaryNativeCenter_route,
      actualOrdinaryJointConnectorNativeEnd432 step hNM cutC lift r0 σ hcover]
    rfl
  simp_rw [hend]
  unfold actualOrdinaryJointConnectorStart432
  -- Actual constructors use the same hcover choice in every bond.
  change (1/(step.L:ℝ)^(4*step.J))*
    (∑d:ActualFirstVariableOffsetChoice step.L step.J,
      u (actualStationaryNativeCenterEquiv N step.L cutF
        ((data.patch e.1.1).site (actualOrdinaryJointSample432 step data e.1.1 d)),e.2)-
      u (actualStationaryNativeCenterEquiv N step.L cutF
        ((data.patch (e.1.1+Paper.unitStep e.1.2)).site
          (actualOrdinaryJointSample432 step data (e.1.1+Paper.unitStep e.1.2) d)),e.2))=_
  rw [Finset.sum_sub_distrib,mul_sub]

/-- Actual physical Z1 Rtot=0, not generic gauge invariance supplied
as a premise. Same original Qbox and one true centered Q1. -/
theorem actualOrdinaryJointZGaugeFromActual432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (u:ActualJointGaugeSite432 N→ℝ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointZ1_432 step data cutF read
      (actualOrdinaryJointRtot432 step data cutF read u)=0:=by
  dsimp
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  funext e
  unfold actualOrdinaryJointZ1_432
  simp only [actualOrdinaryJointRtot432,Sum.elim_inl,Sum.elim_inr]
  rw [actualOrdinaryJointCenteredStraightFromActual432 step hNM cutC cutF lift r0 σ hcover read,
    actualOrdinaryJointStraightGaugeFromActual432 step hNM cutC cutF lift r0 σ hcover read u]
  simp
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryJointZGaugeFromActual432
