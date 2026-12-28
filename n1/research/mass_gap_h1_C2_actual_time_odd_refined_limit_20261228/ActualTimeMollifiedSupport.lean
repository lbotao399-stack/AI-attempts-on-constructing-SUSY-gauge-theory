import XuGap.ActualTimeMollifiedProfile
noncomputable section
open Set Metric
open scoped SchwartzMap
namespace XuGap
theorem actualSpatialMollifier_radius_le_one (n:ℕ):(actualSpatialMollifier n).rOut≤1:=by
  change 1/((n:ℝ)+1)≤1
  apply (div_le_iff₀ (by positivity)).2
  linarith [Nat.cast_nonneg (α:=ℝ) n]
theorem actualTimeMollifiedProfile_support (n:ℕ) (f:TimeTest) {r:ℝ}
    (hf:Function.support ⇑f⊆closedBall (0:ℝ) r) (y:Spatial):
    tsupport (⇑(actualTimeMollifiedProfile n f hf y):Momentum→ℂ)⊆
      closedBall (spaceVector y) (1+2*r):=by
  apply closure_minimal _ isClosed_closedBall
  unfold actualTimeMollifiedProfile
  rw [actualTestShift_support]
  rintro x ⟨z,hz,rfl⟩
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have hh:=scaleProfile_support ⟨1,by norm_num,le_rfl⟩ (actualSpatialMollifier n)
    (timeDilate f (1/2)) (actualTimeHalfProfile_support f hf) 0 hz
  exact (split_norm z).trans (hh.trans (by
    change ((actualSpatialMollifier n).rOut+2*r+‖(0:ℝ)‖)/1≤1+2*r
    simp only [norm_zero,add_zero,div_one]
    linarith [actualSpatialMollifier_radius_le_one n]))
#print axioms XuGap.actualSpatialMollifier_radius_le_one
#print axioms XuGap.actualTimeMollifiedProfile_support
end XuGap
