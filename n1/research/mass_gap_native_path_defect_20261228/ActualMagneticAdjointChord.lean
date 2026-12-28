import Mathlib
namespace XuGap.ActualMagneticAdjointChord
noncomputable section
variable {A:Type*} [NormedRing A] [NormOneClass A]

omit [NormOneClass A] in
theorem oriented_loop_chord (a b:A) (hb:‖b‖≤1) (δ:ℝ) (hδ:0≤δ)
    (r:A) (h : a=r*b) (hloop:‖r-1‖≤δ) : ‖a-b‖≤δ := by
  rw [h,show r*b-b=(r-1)*b by rw [sub_mul,one_mul]]
  exact (norm_mul_le _ _).trans ((mul_le_mul hloop hb (norm_nonneg _) hδ).trans_eq (mul_one _))

omit [NormOneClass A] in
theorem inverse_chord (u v:A) (hv:‖v‖≤1) (hvu:v*u=1) : ‖v-1‖≤‖u-1‖ := by
  have he : v-1=v*(1-u) := by rw [mul_sub,mul_one,hvu]
  rw [he]
  exact (norm_mul_le _ _).trans (by
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans_eq (one_mul _))

omit [NormOneClass A] in
/-- Fundamental unitary chord bounds the actual conjugation on the
color matrix by twice the chord, uniformly in the vector. -/
theorem adjoint_chord (u v z:A) (hv:‖v‖≤1) (hvu:v*u=1) :
    ‖u*z*v-z‖≤2*‖u-1‖*‖z‖ := by
  have he : u*z*v-z=(u-1)*z*v+z*(v-1) := by noncomm_ring
  rw [he]
  calc
    _ ≤ ‖(u-1)*z*v‖+‖z*(v-1)‖ := norm_add_le _ _
    _ ≤ (‖u-1‖*‖z‖)*1+‖z‖*‖u-1‖ := by
      refine add_le_add ?_ ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (inverse_chord u v hv hvu) (norm_nonneg _)))
      exact (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) hv (norm_nonneg _) (by positivity))
    _ = _ := by ring

variable [NormedAlgebra ℝ A]
def adjointAction (u v:A) : A→L[ℝ] A :=
  ((ContinuousLinearMap.mul ℝ A).flip v).comp (ContinuousLinearMap.mul ℝ A u)

omit [NormOneClass A] in
theorem adjointAction_apply (u v z:A) : adjointAction u v z=u*z*v := rfl

omit [NormOneClass A] in
theorem adjointAction_chord (u v:A) (hv:‖v‖≤1) (hvu:v*u=1) :
    ‖adjointAction u v-1‖≤2*‖u-1‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖u*z*v-z‖≤_
  exact adjoint_chord u v z hv hvu

omit [NormOneClass A] in
theorem adjointAction_mul (u v u' v':A) :
    adjointAction u v * adjointAction u' v'=adjointAction (u*u') (v'*v) := by
  ext z
  simp only [ContinuousLinearMap.mul_apply,adjointAction_apply]
  noncomm_ring

omit [NormOneClass A] in
theorem adjointAction_norm (u v:A) (hu:‖u‖≤1) (hv:‖v‖≤1) :
    ‖adjointAction u v‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [adjointAction_apply,one_mul]
  exact (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans_eq (one_mul _)))
    hv (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))

end
end XuGap.ActualMagneticAdjointChord

#print axioms XuGap.ActualMagneticAdjointChord.oriented_loop_chord
#print axioms XuGap.ActualMagneticAdjointChord.inverse_chord
#print axioms XuGap.ActualMagneticAdjointChord.adjoint_chord
#print axioms XuGap.ActualMagneticAdjointChord.adjointAction_apply
#print axioms XuGap.ActualMagneticAdjointChord.adjointAction_chord
#print axioms XuGap.ActualMagneticAdjointChord.adjointAction_mul
#print axioms XuGap.ActualMagneticAdjointChord.adjointAction_norm
