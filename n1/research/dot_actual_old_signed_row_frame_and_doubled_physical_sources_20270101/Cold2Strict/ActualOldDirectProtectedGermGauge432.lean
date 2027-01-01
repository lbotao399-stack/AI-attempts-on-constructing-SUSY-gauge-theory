import ActualOldProtectedConnectorMeanGauge432
import ActualOldFrameVelocityGauge432
import ActualOldNormalizedConnectorRightTangentGauge432

/-! Original ordinary direct protected predictor first germ
with literal physical input direction b; unit coordinate q
specializes to actual B7 direct input, no hard halves. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

def actualOldDirectProtectedGerm432(U:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (b:ActualFrameInput N.val)(t:ℝ):Mat2:=
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let vL:=actualFirstReferenceFrameVelocity432 N U WL D.zL b
  let vR:=actualFirstReferenceFrameVelocity432 N U WR D.zR b
  actualFirstProtectedNormalizedMean432
    (actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR
      (t • b) (D.zL+t • vL) (D.zR+t • vR) D.r0 L J D.axis D.member)

def actualOldProtectedRecordGauge432(g:Site N.val→SU2)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J):
    ActualFirstProtectedBondRecord432 N (I:=I) L J :=
  {D with
    zL:=actualOldFrameLogGauge432 (g D.rootL) D.zL
    zR:=actualOldFrameLogGauge432 (g D.rootR) D.zR}

theorem actualOldDirectProtectedGermGauge432(g:Site N.val→SU2)(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(b:ActualFrameInput N.val)(t:ℝ)
    (hL:actualFirstReferenceFrameVelocity432 N (actualOldJetGaugeField432 g U)
      (actualOrderedFrameTable D.rootL D.lift D.σL) (actualOldFrameLogGauge432 (g D.rootL) D.zL)
      (actualOldFrameInputGauge432 g b)=actualOldFrameLogGauge432 (g D.rootL)
        (actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL b))
    (hR:actualFirstReferenceFrameVelocity432 N (actualOldJetGaugeField432 g U)
      (actualOrderedFrameTable D.rootR D.lift D.σR) (actualOldFrameLogGauge432 (g D.rootR) D.zR)
      (actualOldFrameInputGauge432 g b)=actualOldFrameLogGauge432 (g D.rootR)
        (actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR b)):
    actualOldDirectProtectedGerm432 N (actualOldJetGaugeField432 g U) (actualOldProtectedRecordGauge432 N g D)
      (actualOldFrameInputGauge432 g b) t=
      fundamental (g D.rootL)*actualOldDirectProtectedGerm432 N U D b t*fundamental ((g D.rootR)⁻¹):=by
  unfold actualOldDirectProtectedGerm432 actualOldProtectedRecordGauge432
  dsimp only
  rw [hL,hR,←actualOldFrameInputGaugeSmul432]
  let RL:=actualOldFrameLogGaugeLinear432 (I:=I) (g D.rootL)
  let RR:=actualOldFrameLogGaugeLinear432 (I:=I) (g D.rootR)
  let vL:=actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL b
  let vR:=actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR b
  change actualFirstProtectedNormalizedMean432
      (actualFirstProtectedConnectorMean432 (actualOldJetGaugeField432 g U) D.rootL D.rootR D.lift D.σL D.σR
        (actualOldFrameInputGauge432 g (t • b)) (RL D.zL+t • RL vL) (RR D.zR+t • RR vR) D.r0 L J D.axis D.member)=_
  rw [←RL.map_smul,←RL.map_add,←RR.map_smul,←RR.map_add]
  change actualFirstProtectedNormalizedMean432
      (actualFirstProtectedConnectorMean432 (actualOldJetGaugeField432 g U) D.rootL D.rootR D.lift D.σL D.σR
        (actualOldFrameInputGauge432 g (t • b)) (actualOldFrameLogGauge432 (g D.rootL) (D.zL+t • vL))
        (actualOldFrameLogGauge432 (g D.rootR) (D.zR+t • vR)) D.r0 L J D.axis D.member)=_
  rw [actualOldProtectedConnectorMeanGauge432 N g U D (t • b) (D.zL+t • vL) (D.zR+t • vR),
    actualOldNormalizedConnectorGauge432]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDirectProtectedGermGauge432
