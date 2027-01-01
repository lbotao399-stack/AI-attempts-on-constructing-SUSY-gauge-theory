import ActualOldFramePairMatrixGauge432
import ActualOldFrameObjectiveGauge432
import ActualOldNormalizedConnectorGauge432

/-! Exact actual protected rooted frame and inverse preliminary
matrix definitions from ActualFirstProtectedPredictorReadAgreement432.
Original common-root log, not member-dependent independent z. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstProtectedRootFrameMatrix432
    (Ubar:Config n)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):Mat2:=
  actualFrameExp (fun c=>-z (r0,c))*
    actualFrameExp (fun c=>z (x,c))*
    actualFramePathMatrix Ubar a root (actualOrderedLiftRoute σ (lift x))

def actualFirstProtectedRootFrameInverse432
    (Ubar:Config n)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):Mat2:=
  actualFramePathMatrix Ubar a (endSigned root (actualOrderedLiftRoute σ (lift x)))
      (reverseGaugeRoute (actualOrderedLiftRoute σ (lift x)))*
    actualFrameExp (fun c=>-z (x,c))*
    actualFrameExp (fun c=>z (r0,c))

theorem actualOldProtectedRootFrameGauge432(g:Site n→SU2)(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):
    actualFirstProtectedRootFrameMatrix432 (actualOldJetGaugeField432 g U) r lift σ
      (actualOldFrameInputGauge432 g a) (actualOldFrameLogGauge432 (g r) z) r0 x=
      fundamental (g r)*actualFirstProtectedRootFrameMatrix432 U r lift σ a z r0 x*
        fundamental ((g (endSigned r (actualOrderedLiftRoute σ (lift x))))⁻¹):=by
  unfold actualFirstProtectedRootFrameMatrix432
  simp only [actualOldFrameLogGauge432,actualOldRootColorRotateNeg432,
    actualOldFrameExpGauge432,actualOldFramePathMatrixGauge432]
  let F:=fundamental (g r)
  let R:=fundamental (g r)⁻¹
  let A:=actualFrameExp (fun c=>-z (r0,c))
  let B:=actualFrameExp (fun c=>z (x,c))
  let C:=actualFramePathMatrix U a r (actualOrderedLiftRoute σ (lift x))
  let S:=fundamental (g (endSigned r (actualOrderedLiftRoute σ (lift x))))⁻¹
  change (F*A*R)*(F*B*R)*(F*C*S)=F*(A*B*C)*S
  rw [show (F*A*R)*(F*B*R)*(F*C*S)=F*A*(R*F)*B*(R*F)*C*S by noncomm_ring]
  have h:R*F=1:=actualOldFundProductInv432 (g r)
  rw [h,mul_one,mul_one]
  noncomm_ring

theorem actualOldProtectedRootFrameInverseGauge432(g:Site n→SU2)(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):
    actualFirstProtectedRootFrameInverse432 (actualOldJetGaugeField432 g U) r lift σ
      (actualOldFrameInputGauge432 g a) (actualOldFrameLogGauge432 (g r) z) r0 x=
      fundamental (g (endSigned r (actualOrderedLiftRoute σ (lift x))))*
        actualFirstProtectedRootFrameInverse432 U r lift σ a z r0 x*fundamental ((g r)⁻¹):=by
  unfold actualFirstProtectedRootFrameInverse432
  simp only [actualOldFrameLogGauge432,actualOldRootColorRotateNeg432,
    actualOldFrameExpGauge432,actualOldFramePathMatrixGauge432,actualGaugeReverseEnd]
  let F:=fundamental (g r)
  let R:=fundamental (g r)⁻¹
  let A:=actualFramePathMatrix U a (endSigned r (actualOrderedLiftRoute σ (lift x)))
      (reverseGaugeRoute (actualOrderedLiftRoute σ (lift x)))
  let B:=actualFrameExp (fun c=>-z (x,c))
  let C:=actualFrameExp (fun c=>z (r0,c))
  let S:=fundamental (g (endSigned r (actualOrderedLiftRoute σ (lift x))))
  change (S*A*R)*(F*B*R)*(F*C*R)=S*(A*B*C)*R
  rw [show (S*A*R)*(F*B*R)*(F*C*R)=S*A*(R*F)*B*(R*F)*C*R by noncomm_ring]
  have h:R*F=1:=actualOldFundProductInv432 (g r)
  rw [h,mul_one,mul_one]
  noncomm_ring
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldProtectedRootFrameGauge432
#print axioms Step17Source.Occupied.HardTwo.actualOldProtectedRootFrameInverseGauge432
