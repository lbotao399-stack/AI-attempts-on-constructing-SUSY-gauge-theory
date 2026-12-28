import XuGap.ActualBoostedCropInput
import XuGap.ActualRefinedBoostTime
import XuGap.RestSpace
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 {S:JointSpectrum H} [Group L] [TopologicalSpace L] (A:LorentzAction S L)
theorem actualBoostDualTime_phase (t r:ℝ) (a:L)
    (ha:A.momentum a=rapidityMap actualLongitudinalAxis t) (p:FourMomentum):
    translationWave (splitPosition (r • actualBoostTimeAxis t)) p=
    translationWave (splitPosition (r • axis 0)) (A.momentum a p):=by
  rw [←scaled_phase r,←scaled_phase r]
  unfold offsetPhase
  rw [real_inner_smul_right,real_inner_smul_right,actualBoostTimeAxis_inner,ha]
  have h:⟪axis 0,jointVector (rapidityMap actualLongitudinalAxis t p)⟫_ℝ=
      (rapidityMap actualLongitudinalAxis t p).1:=by
    rw [jointVector_pair,show splitPosition (axis 0)=(1,0) from rfl]
    simp
  rw [h,actualLongitudinalBoost_time]
theorem actualBoostDualTime_move (t r:ℝ) (a:L)
    (ha:A.momentum a=rapidityMap actualLongitudinalAxis t):
    S.move (r • actualBoostTimeAxis t)=S.move ((A.position a).symm (r • axis 0)):=by
  change S.read (translationWave (splitPosition (r • actualBoostTimeAxis t)))=
    S.read (translationWave (splitPosition ((A.position a).symm (r • axis 0))))
  apply S.congr (translationWave_bounded _) (translationWave_bounded _)
  intro p hp
  rw [actualBoostDualTime_phase A t r a ha,←A.dual a ((A.position a).symm (r • axis 0)) p,
    LinearEquiv.apply_symm_apply]
#print axioms XuGap.actualBoostDualTime_phase
#print axioms XuGap.actualBoostDualTime_move
end XuGap
