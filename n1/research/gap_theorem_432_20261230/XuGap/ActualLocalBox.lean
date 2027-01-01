import XuGap.ActualCoordinateProjection

set_option maxHeartbeats 1000000

noncomputable section

open Set Metric

open scoped SchwartzMap

namespace XuGap

theorem actualTimeAxis_norm : ‖actualTimeAxis‖=1 := by
  have h : ‖actualTimeAxis‖^2=1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [actualTimeAxis_apply]
  nlinarith [norm_nonneg actualTimeAxis]

theorem actualCoordinate_norm (x : Momentum) :
    ‖x‖≤|actualTimeProjection x|+‖actualSpaceProjection x‖ := by
  have heq : actualTimeProjection x • actualTimeAxis+actualSpaceProjection x=x := by
    unfold actualSpaceProjection
    change actualTimeProjection x • actualTimeAxis + (x-actualTimeProjection x • actualTimeAxis)=x
    abel
  conv_lhs => rw [← heq]
  exact (norm_add_le _ _).trans (by rw [norm_smul,actualTimeAxis_norm,mul_one,Real.norm_eq_abs])

end XuGap
