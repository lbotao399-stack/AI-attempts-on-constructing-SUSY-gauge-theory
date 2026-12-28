import XuGap.ActualCylinderMotion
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

theorem actualLocalBox_support (r : ℝ) (f : 𝓢(Momentum,ℂ))
    (hf : f∈actualTimeTests 0 (4*r) ⊓ actualSpatialTests 0 (2*r)) :
    Function.support ⇑f ⊆ {x : Momentum | |actualTimeProjection x|+‖actualSpaceProjection x‖<6*r} := by
  intro x hx
  have ht : actualTimeProjection x∈ball 0 (4*r) := hf.1 hx
  have hs : actualSpaceProjection x∈ball 0 (2*r) := hf.2 hx
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
  rw [mem_ball,dist_zero_right] at hs
  change |actualTimeProjection x|+‖actualSpaceProjection x‖<6*r
  exact (add_lt_add ht hs).trans_eq (by ring)

theorem actualLocalBox_ball (r : ℝ) (f : 𝓢(Momentum,ℂ))
    (hf : f∈actualTimeTests 0 (4*r) ⊓ actualSpatialTests 0 (2*r)) :
    Function.support ⇑f ⊆ ball 0 (6*r) := by
  intro x hx
  rw [mem_ball,dist_zero_right]
  exact (actualCoordinate_norm x).trans_lt (actualLocalBox_support r f hf hx)

theorem actualLocalBox_strictly_supported {r η : ℝ} (h : 6*r<η) (f : 𝓢(Momentum,ℂ))
    (hf : f∈actualTimeTests 0 (4*r) ⊓ actualSpatialTests 0 (2*r)) :
    tsupport ⇑f ⊆ ball 0 η := by
  have hsub := (actualLocalBox_ball r f hf).trans ball_subset_closedBall
  exact (closure_minimal hsub isClosed_closedBall).trans (closedBall_subset_ball h)

theorem actualLocalBox_strictCone {r η : ℝ} (h : 6*r<η) (f : 𝓢(Momentum,ℂ))
    (hf : f∈actualTimeTests 0 (4*r) ⊓ actualSpatialTests 0 (2*r)) :
    tsupport ⇑f ⊆ {x : Momentum | |actualTimeProjection x|+‖actualSpaceProjection x‖<η} := by
  let K := {x : Momentum | |actualTimeProjection x|+‖actualSpaceProjection x‖≤6*r}
  have hK : IsClosed K := isClosed_le (by fun_prop) continuous_const
  have hsub : Function.support ⇑f ⊆ K := by
    intro x hx
    have hlt : |actualTimeProjection x|+‖actualSpaceProjection x‖<6*r := actualLocalBox_support r f hf hx
    exact hlt.le
  intro x hx
  have hh : |actualTimeProjection x|+‖actualSpaceProjection x‖≤6*r := closure_minimal hsub hK hx
  exact hh.trans_lt h

#print axioms XuGap.actualLocalBox_strictCone
#print axioms XuGap.actualLocalBox_strictly_supported
#print axioms XuGap.actualTimeAxis_norm
#print axioms XuGap.actualCoordinate_norm
#print axioms XuGap.actualLocalBox_support
#print axioms XuGap.actualLocalBox_ball
end XuGap
