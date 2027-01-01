import ActualOldFrameSmallHessianUnit432
import ActualOldDirectDQColorGaugeFromPhysical432
import ActualOldDirectPredictorMeanPositive432

/-! Actual original old DQ covariance at a true weak branch:
literal actual H0 comparisons at the two physical root frames
and original normalized predictor nonzero suffice (no independent
branch H units, derivative data, or second normalization). -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

theorem actualOldDirectReferenceDQGaugeFromWeakH432
    (g:Site N.val→SU2)(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(q:ActualOldDirectCol432 N)(c:Fin 3)
    (hHL:‖actualFrameJacobian U (actualOrderedFrameTable D.rootL D.lift D.σL) 0 D.zL-frameH0‖≤(1/2:ℝ))
    (hHR:‖actualFrameJacobian U (actualOrderedFrameTable D.rootR D.lift D.σR) 0 D.zR-frameH0‖≤(1/2:ℝ))
    (hn:actualOldDirectReferencePredictorMatrix432 N U D≠0):
    actualOldDirectReferenceDQValue432 N U D c q=
      ∑k:Fin 3,adjColor ((g D.rootL)⁻¹) c k*
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
          (actualOldProtectedRecordGauge432 N g D)
          (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) k:=by
  exact actualOldDirectReferenceDQGaugeFromPhysical432 N g U D q c
    (actualOldFrameSmallHessianUnit432 _ hHL) (actualOldFrameSmallHessianUnit432 _ hHR)
    (actualOldDirectProtectedMeanPositive432 N U D (actualOldDirectFrameInput432 N q) hn)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDirectReferenceDQGaugeFromWeakH432
