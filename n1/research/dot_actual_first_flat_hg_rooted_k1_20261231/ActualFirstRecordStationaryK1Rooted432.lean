import ActualFrameFlatProjectedY432
import ActualFirstStationaryConnectorTangent432

/-! Complete literal per-record first stationary rooted predictor
identity. Actual mixed G and H0 from true exponential chord
objective; actual forward/inverse complete connector derivatives;
ordinary normalized J-fold mean and original compiled rootedBond.
No per-bond arbitrary K1 receipt. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

theorem actualOrdinaryFrameLinearJetMean432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n):
    actualOrdinaryFrameLinearJet W A= -actualFramePairInputMean432 W A:=by
  unfold actualOrdinaryFrameLinearJet
  rw [actualFrameFlatInputDerivativeMean432 W C,frameH0Inverse,
    Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Matrix.mulVec_smul,actualFrameInputMeanProjected432 W C]
  funext p
  simp [Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem actualOrdinaryRootFrameTangentResponse432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (root x:I)(A:ActualFrameInput n)(c:Fin 3)
    (hroot:W.preliminary root=[]):
    actualOrdinaryRootFrameTangent432 W root x A c=
      frameResponse W.site W.pair W.weight (fun e=>A (e,c)) x-
      frameResponse W.site W.pair W.weight (fun e=>A (e,c)) root:=by
  unfold actualOrdinaryRootFrameTangent432
  rw [actualOrdinaryFrameLinearJetMean432 W C]
  have h:=actualFramePairInputMeanRootedResponse432 W C A root x c
  simpa [hroot,sumSigned,Pi.neg_apply] using h

variable {N:ℕ+}
theorem actualFirstRecordStationaryK1Rooted432
    (step:ActualOrdinaryHistoryStep)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J)
    (A:ActualFrameInput N.val)(c:Fin 3):
    actualOrdinaryPredictorK1 step.L step.J
      (actualOrderedFrameTable D.rootL D.lift D.σL)
      (actualOrderedFrameTable D.rootR D.lift D.σR)
      (actualFirstTableStationaryRoster432 step D) A c=
      actualFirstRecordRootedBondLinear432 D (fun e=>A (e,c)):=by
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let CL:=actualOrderedFrameRouteCertificate D.rootL D.lift D.σL
  let CR:=actualOrderedFrameRouteCertificate D.rootR D.lift D.σR
  let R:=actualFirstTableStationaryRoster432 step D
  have hL:WL.preliminary D.r0=[]:=by
    simp [WL,actualOrderedFrameTable,D.rootLift,actualOrderedRouteSelf]
  have hR:WR.preliminary D.r0=[]:=by
    simp [WR,actualOrderedFrameTable,D.rootLift,actualOrderedRouteSelf]
  apply actualFirstStationaryK1FromSamples432 D A c R
  · intro d
    have h:=actualOrdinaryConnectorTangentColor432 step.L step.J WL WR R A d c
    have hd:actualOrdinaryConnectorTangent432 step.L step.J WL WR R A d c=
        actualFirstStationaryRootedSample432 D (fun e=>A (e,c)) d:=by
      unfold actualOrdinaryConnectorTangent432
      change actualOrdinaryRootFrameTangent432 WL D.r0 (D.member d) A c+
        sumSigned (fun e=>A (e,c)) (WL.site (D.member d))
          (List.replicate step.L (.inl D.axis))-
        actualOrdinaryRootFrameTangent432 WR D.r0 (D.member d) A c=_
      rw [actualOrdinaryRootFrameTangentResponse432 WL CL _ _ A c hL,
        actualOrdinaryRootFrameTangentResponse432 WR CR _ _ A c hR]
      rfl
    rw [hd] at h
    exact h
  · intro t
    exact actualOrdinaryBondAverageLieReadMean432 step.L step.J WL WR R A t c

end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
/-- Discharge the previous named whole table receipt by the actual
per-record physical source. No new stationary K1 row premise. -/
theorem actualFirstReferenceK1RootedFromPhysical432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))
    (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy):
    ActualFirstReferenceK1RootedReceipt432 step hNM cutN cutOut Ucopy T:=by
  intro A e c
  unfold actualFirstTableStationaryQ1_432
  exact actualFirstRecordStationaryK1Rooted432 step _ _ c

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.HardTwo.actualFirstRecordStationaryK1Rooted432
#print axioms Step17Source.Occupied.Marked.actualFirstReferenceK1RootedFromPhysical432
