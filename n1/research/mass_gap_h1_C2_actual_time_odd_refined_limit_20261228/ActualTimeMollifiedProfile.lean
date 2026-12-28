import XuGap.ActualTimeSpatialIntegral
import XuGap.ActualPointTimeMollifier
import XuGap.ActualContinuumSmearShift
noncomputable section
open MeasureTheory Set Metric
open scoped SchwartzMap
namespace XuGap
theorem actualTimeHalfProfile_support (f:TimeTest) {r:ℝ}
    (hf:Function.support ⇑f⊆closedBall (0:ℝ) r):
    Function.support ⇑(timeDilate f (1/2))⊆closedBall (0:ℝ) (2*r):=by
  intro t ht
  have h: (1/2:ℝ)*t∈Function.support ⇑f:=by
    change f ((1/2:ℝ)*t)≠0
    intro h
    exact ht (by rw [timeDilate_apply f (by norm_num),h,smul_zero])
  have hh:=hf h
  rw [mem_closedBall,dist_zero_right,norm_mul,Real.norm_of_nonneg (by norm_num:0≤(1/2:ℝ))] at hh
  rw [mem_closedBall,dist_zero_right]
  linarith
def actualTimeMollifiedProfile (n:ℕ) (f:TimeTest) {r:ℝ}
    (hf:Function.support ⇑f⊆closedBall (0:ℝ) r) (y:Spatial):SpaceTest:=
  actualTestShift (spaceVector y)
    (scaledTest ⟨1,by norm_num,le_rfl⟩ (actualSpatialMollifier n) (timeDilate f (1/2))
      (actualTimeHalfProfile_support f hf) 0)
theorem actualTimeMollifiedProfile_compact (n:ℕ) (f:TimeTest) {r:ℝ}
    (hf:Function.support ⇑f⊆closedBall (0:ℝ) r) (y:Spatial):
    HasCompactSupport (⇑(actualTimeMollifiedProfile n f hf y):Momentum→ℂ):=
  actualTestShift_compact _ (scaledTest_compact _ _ _ (actualTimeHalfProfile_support f hf) _) _
theorem actualTimeMollifiedProfile_value (n:ℕ) (f:TimeTest) {r:ℝ}
    (hf:Function.support ⇑f⊆closedBall (0:ℝ) r) (y z:Spatial) (t:ℝ):
    actualTimeMollifiedProfile n f hf y (t • axis 0+spaceVector (y+z))=
      ((actualSpatialMollifier n).normed volume z:ℂ)*((1/2:ℝ) • f ((1/2:ℝ)*t)):=by
  have hh:splitPosition (t • axis 0+spaceVector z)=(t,z):=by
    rw [←actualJointVector_time_space]
    exact actualTimeSpatialEquiv.right_inv (t,z)
  have h1:timePart (t • axis 0+spaceVector z)=t:=congrArg Prod.fst hh
  have h2:spatialPart (t • axis 0+spaceVector z)=z:=congrArg Prod.snd hh
  unfold actualTimeMollifiedProfile
  rw [actualTestShift_apply,show t • axis 0+spaceVector (y+z)-spaceVector y=t • axis 0+spaceVector z by rw [map_add];abel]
  change (1:ℝ)⁻¹ • (((actualSpatialMollifier n).normed volume ((1:ℝ) • spatialPart (t • axis 0+spaceVector z)):ℂ)*
    timeDilate f (1/2) (1*timePart (t • axis 0+spaceVector z)-0))=_
  rw [inv_one,one_smul,one_smul,one_mul,sub_zero,h1,h2,timeDilate_apply f (by norm_num)]
#print axioms XuGap.actualTimeHalfProfile_support
#print axioms XuGap.actualTimeMollifiedProfile_compact
#print axioms XuGap.actualTimeMollifiedProfile_value
end XuGap
