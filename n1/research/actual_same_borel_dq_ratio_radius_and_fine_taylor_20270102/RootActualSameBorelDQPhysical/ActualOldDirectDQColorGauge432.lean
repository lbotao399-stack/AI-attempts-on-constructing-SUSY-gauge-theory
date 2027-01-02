import ActualOldDQOutputColorGauge432
import ActualOldDirectReferenceDQCore432

/-! Literal B7 actual arbitrary physical DQ color row covariance.
Same genuine direct normalized mean, input rotation at store,
output inverse at actual rootL. No new numerical fit. -/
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

def actualOldDirectProtectedColor432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:ActualFrameInput N.val)(c:Fin 3):ℝ:=
  colorCoeff (deriv (actualOldDirectProtectedGerm432 N U D A) 0*
      star (actualOldDirectProtectedGerm432 N U D A 0)) c

theorem actualOldDirectProtectedUnitColor432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(q:ActualOldDirectCol432 N)(c:Fin 3):
    actualOldDirectProtectedColor432 N U D (actualOldDirectFrameInput432 N q) c=
      actualOldDirectReferenceDQValue432 N U D c q:=by
  unfold actualOldDirectProtectedColor432 actualOldDirectReferenceDQValue432
  rw [←actualOldDirectReferenceGermEq432,actualOldDirectReferenceGermAtZero432]

set_option maxHeartbeats 2000000 in
theorem actualOldDirectProtectedColorGauge432(g:Site N.val→SU2)(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:ActualFrameInput N.val)(c:Fin 3)
    (hL:actualFirstReferenceFrameVelocity432 N (actualOldJetGaugeField432 g U)
      (actualOrderedFrameTable D.rootL D.lift D.σL) (actualOldFrameLogGauge432 (g D.rootL) D.zL)
      (actualOldFrameInputGauge432 g A)=actualOldFrameLogGauge432 (g D.rootL)
        (actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL A))
    (hR:actualFirstReferenceFrameVelocity432 N (actualOldJetGaugeField432 g U)
      (actualOrderedFrameTable D.rootR D.lift D.σR) (actualOldFrameLogGauge432 (g D.rootR) D.zR)
      (actualOldFrameInputGauge432 g A)=actualOldFrameLogGauge432 (g D.rootR)
        (actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR A))
    (d:Mat2)(hd:HasDerivAt (actualOldDirectProtectedGerm432 N U D A) d 0):
    actualOldDirectProtectedColor432 N U D A c=
      ∑k:Fin 3,adjColor ((g D.rootL)⁻¹) c k*
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
          (actualOldProtectedRecordGauge432 N g D) (actualOldFrameInputGauge432 g A) k:=by
  let Q:=actualOldDirectProtectedGerm432 N U D A
  let Q':=actualOldDirectProtectedGerm432 N (actualOldJetGaugeField432 g U)
    (actualOldProtectedRecordGauge432 N g D) (actualOldFrameInputGauge432 g A)
  have he:Q'=ᶠ[nhds 0] fun t=>fundamental (g D.rootL)*Q t*fundamental ((g D.rootR)⁻¹):=
    Filter.Eventually.of_forall (fun t=>actualOldDirectProtectedGermGauge432 N g U D A t hL hR)
  have hh:=actualOldNormalizedConnectorRightTangentGauge432 Q Q' (g D.rootL) (g D.rootR) d hd he
  unfold actualOldDirectProtectedColor432
  change colorCoeff (deriv Q 0*star (Q 0)) c=
    ∑k:Fin 3,adjColor ((g D.rootL)⁻¹) c k*colorCoeff (deriv Q' 0*star (Q' 0)) k
  rw [←actualOldColorCoeffConjugateInverse432,hh]
  rw [show fundamental (g D.rootL)⁻¹*(fundamental (g D.rootL)*(deriv Q 0*star (Q 0))*
      fundamental (g D.rootL)⁻¹)*fundamental (g D.rootL)=
      (fundamental (g D.rootL)⁻¹*fundamental (g D.rootL))*(deriv Q 0*star (Q 0))*
      (fundamental (g D.rootL)⁻¹*fundamental (g D.rootL)) by noncomm_ring,
      actualOldFundProductInv432,one_mul,mul_one]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDirectProtectedColorGauge432
