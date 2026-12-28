import XuGap.ActualTimeMollifiedSupport
noncomputable section
open Set Metric
open scoped SchwartzMap
namespace XuGap
theorem actualTimeMollifiedProfile_support_sharp (n:ℕ) (f:TimeTest) {r:ℝ}
    (hf:Function.support ⇑f⊆closedBall (0:ℝ) r) (y:Spatial):
    tsupport (⇑(actualTimeMollifiedProfile n f hf y):Momentum→ℂ)⊆
      closedBall (spaceVector y) ((actualSpatialMollifier n).rOut+2*r):=by
  apply closure_minimal _ isClosed_closedBall
  unfold actualTimeMollifiedProfile
  rw [actualTestShift_support]
  rintro x ⟨z,hz,rfl⟩
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have hh:=scaleProfile_support ⟨1,by norm_num,le_rfl⟩ (actualSpatialMollifier n)
    (timeDilate f (1/2)) (actualTimeHalfProfile_support f hf) 0 hz
  exact (split_norm z).trans (hh.trans (by
    change ((actualSpatialMollifier n).rOut+2*r+‖(0:ℝ)‖)/1≤_
    simp))
#print axioms XuGap.actualTimeMollifiedProfile_support_sharp
end XuGap
