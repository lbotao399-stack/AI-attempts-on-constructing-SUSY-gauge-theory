import XuGap.ActualCylinderMotion
noncomputable section
open Set Metric
open scoped SchwartzMap
namespace XuGap

theorem actualCylinderShift_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Momentum →L[ℝ] E) (f : 𝓢(Momentum,ℂ)) (w : Momentum) (c : E) (r : ℝ)
    (hf : Function.support ⇑f ⊆ P ⁻¹' ball c r) :
    Function.support ⇑(actualTestShift w f) ⊆ P ⁻¹' ball (P w+c) r := by
  rw [actualTestShift_support]
  rintro x ⟨y,hy,rfl⟩
  have hh := hf hy
  change P y ∈ ball c r at hh
  change P (w+y)∈ball (P w+c) r
  rw [map_add]
  simpa [mem_ball,dist_eq_norm] using hh

theorem actual_shifted_ball_bound {E : Type*} [NormedAddCommGroup E] (x a : E) (r : ℝ)
    (hx : x∈ball (a+0) r) (ha : ‖a‖≤r) : x∈ball 0 (2*r) := by
  rw [add_zero,mem_ball,dist_eq_norm] at hx
  rw [mem_ball,dist_zero_right]
  have hh := norm_add_le (x-a) a
  rw [sub_add_cancel] at hh
  exact hh.trans_lt ((add_lt_add_of_lt_of_le hx ha).trans_eq (by ring))

theorem actual_projected_ball_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hp : ∀ x, P (P x)=P x) (hp' : ∀ x, ‖P x‖≤‖x‖)
    (x c : E) (r : ℝ) (hx : P x∈ball (P (-c)+c) r) : P x∈ball 0 r := by
  rw [mem_ball,dist_eq_norm] at hx
  rw [mem_ball,dist_zero_right]
  have hh := hp' (P x-(P (-c)+c))
  rw [map_sub,hp x] at hh
  have hc : P (P (-c)+c)=0 := by rw [map_add,hp,map_neg,neg_add_cancel]
  rw [hc,sub_zero] at hh
  exact hh.trans_lt hx

theorem actualCylinder_small_space (P : Momentum →L[ℝ] Momentum) (f : 𝓢(Momentum,ℂ)) (w : Momentum) (r : ℝ)
    (hf : Function.support ⇑f ⊆ P ⁻¹' ball 0 r) (hw : ‖P w‖≤r) :
    Function.support ⇑(actualTestShift w f) ⊆ P ⁻¹' ball 0 (2*r) :=
  (actualCylinderShift_support P f w 0 r hf).trans (fun x hx => actual_shifted_ball_bound (P x) (P w) r hx hw)

theorem actualCylinder_center_space (P : Momentum →L[ℝ] Momentum)
    (hp : ∀ x, P (P x)=P x) (hp' : ∀ x, ‖P x‖≤‖x‖)
    (f : 𝓢(Momentum,ℂ)) (c : Momentum) (r : ℝ)
    (hf : Function.support ⇑f ⊆ P ⁻¹' ball c r) :
    Function.support ⇑(actualTestShift (-c) f) ⊆ P ⁻¹' ball 0 r :=
  (actualCylinderShift_support P f (-c) c r hf).trans (fun x hx => actual_projected_ball_center P hp hp' x c r hx)

theorem actualTestShift_small_space {r : ℝ} (f : 𝓢(Momentum,ℂ))
    (hf : f∈actualSpatialTests 0 r) (w : Momentum)
    (hw : ‖actualSpaceProjection w‖≤r) :
    actualTestShift w f∈actualSpatialTests 0 (2*r) :=
  actualCylinder_small_space actualSpaceProjection f w r hf hw

theorem actualTestShift_space_center (c : Momentum) (r : ℝ) (f : 𝓢(Momentum,ℂ))
    (hf : f∈actualSpatialTests c r) :
    actualTestShift (-c) f∈actualSpatialTests 0 r :=
  actualCylinder_center_space actualSpaceProjection actualSpaceProjection_idem actualSpaceProjection_contract f c r hf

theorem actualTestShift_zero (f : 𝓢(Momentum,ℂ)) : actualTestShift 0 f=f := by
  ext x
  rw [actualTestShift_apply,sub_zero]

#print axioms XuGap.actual_shifted_ball_bound
#print axioms XuGap.actual_projected_ball_center
#print axioms XuGap.actualCylinderShift_support
#print axioms XuGap.actualCylinder_small_space
#print axioms XuGap.actualCylinder_center_space
#print axioms XuGap.actualTestShift_small_space
#print axioms XuGap.actualTestShift_space_center
#print axioms XuGap.actualTestShift_zero
end XuGap
