import ActualOldDirectProtectedGermDerivative432
import ActualOldFrameGaugeNonsingular432
import ActualOldDirectDQColorGaugeRebound432

/-! Original single-lattice direct DQ covariance from one actual
nonsingular Hessian at each actual endpoint and nonzero actual
mean. No separately supplied transformed branch derivative. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

theorem actualOldDirectProtectedColorGaugeFromPhysical432
    (g:Site N.val→SU2)(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:ActualFrameInput N.val)(c:Fin 3)
    (hHL:IsUnit (actualFrameJacobian U (actualOrderedFrameTable D.rootL D.lift D.σL) 0 D.zL).det)
    (hHR:IsUnit (actualFrameJacobian U (actualOrderedFrameTable D.rootR D.lift D.σR) 0 D.zR).det)
    (hr:0<actualOldDirectMeanRadius432 (actualOldDirectUnnormalizedGerm432 N U D A) 0):
    actualOldDirectProtectedColor432 N U D A c=
      ∑k:Fin 3,adjColor ((g D.rootL)⁻¹) c k*
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
          (actualOldProtectedRecordGauge432 N g D) (actualOldFrameInputGauge432 g A) k:=by
  obtain ⟨d,hd⟩:=actualOldDirectProtectedGermDerivative432 N U D A hr
  exact actualOldDirectProtectedColorGauge432 N g U D A c
    (actualOldOriginalFrameVelocityGaugeFromOneUnit432 N g U D.rootL D.lift D.σL D.zL A hHL)
    (actualOldOriginalFrameVelocityGaugeFromOneUnit432 N g U D.rootR D.lift D.σR D.zR A hHR)
    d hd

theorem actualOldDirectReferenceDQGaugeFromPhysical432
    (g:Site N.val→SU2)(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(q:ActualOldDirectCol432 N)(c:Fin 3)
    (hHL:IsUnit (actualFrameJacobian U (actualOrderedFrameTable D.rootL D.lift D.σL) 0 D.zL).det)
    (hHR:IsUnit (actualFrameJacobian U (actualOrderedFrameTable D.rootR D.lift D.σR) 0 D.zR).det)
    (hr:0<actualOldDirectMeanRadius432
      (actualOldDirectUnnormalizedGerm432 N U D (actualOldDirectFrameInput432 N q)) 0):
    actualOldDirectReferenceDQValue432 N U D c q=
      ∑k:Fin 3,adjColor ((g D.rootL)⁻¹) c k*
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
          (actualOldProtectedRecordGauge432 N g D)
          (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) k:=by
  rw [←actualOldDirectProtectedUnitColor432]
  exact actualOldDirectProtectedColorGaugeFromPhysical432 N g U D
    (actualOldDirectFrameInput432 N q) c hHL hHR hr
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDirectReferenceDQGaugeFromPhysical432
