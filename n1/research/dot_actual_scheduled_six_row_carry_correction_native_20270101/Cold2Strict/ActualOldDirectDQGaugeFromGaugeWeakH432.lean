import ActualOldDirectDQColorGaugeFromPhysical432
import ActualOldDirectPredictorMeanPositive432
import ActualOldFrameSmallHessianUnit432
import ActualOldFrameGaugeUnitFromImage432

/-! Actual OLD protected DQ covariance on the true local weak
gauge, even if the original coordinates are not weak. Only the
actual two transformed Hessian H0 comparisons and original
actual normalized predictor nonzero are required. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

theorem actualOldDirectReferenceDQGaugeFromGaugeWeakH432
    (g:Site N.val→SU2)(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(q:ActualOldDirectCol432 N)(c:Fin 3)
    (hHL:‖actualFrameJacobian (actualOldJetGaugeField432 g U)
      (actualOrderedFrameTable D.rootL D.lift D.σL) 0
      (actualOldFrameLogGauge432 (g D.rootL) D.zL)-frameH0‖≤(1/2:ℝ))
    (hHR:‖actualFrameJacobian (actualOldJetGaugeField432 g U)
      (actualOrderedFrameTable D.rootR D.lift D.σR) 0
      (actualOldFrameLogGauge432 (g D.rootR) D.zR)-frameH0‖≤(1/2:ℝ))
    (hn:actualOldDirectReferencePredictorMatrix432 N U D≠0):
    actualOldDirectReferenceDQValue432 N U D c q=
      ∑k:Fin 3,adjColor ((g D.rootL)⁻¹) c k*
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
          (actualOldProtectedRecordGauge432 N g D)
          (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) k:=by
  exact actualOldDirectReferenceDQGaugeFromPhysical432 N g U D q c
    (actualOldOriginalFrameGaugeUnitFromImage432 N g U D.rootL D.lift D.σL D.zL
      (actualOldFrameSmallHessianUnit432 _ hHL))
    (actualOldOriginalFrameGaugeUnitFromImage432 N g U D.rootR D.lift D.σR D.zR
      (actualOldFrameSmallHessianUnit432 _ hHR))
    (actualOldDirectProtectedMeanPositive432 N U D (actualOldDirectFrameInput432 N q) hn)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDirectReferenceDQGaugeFromGaugeWeakH432
