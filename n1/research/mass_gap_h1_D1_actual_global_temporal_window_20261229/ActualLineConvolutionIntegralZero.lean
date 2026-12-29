import XuGap.ActualLineConvolution
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace XuGap
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
/-- A literal line convolution on Schwartz tests moves to the same translated
operator argument, with scalar Fubini under a common bounded norm. -/
theorem actualLineConvolution_integral_zero (v:Momentum) (u:𝓢(ℝ,ℂ)) (f:SpaceTest)
    (M:Momentum→E) (hM:Continuous M) {C:ℝ} (_hC:0≤C) (hB:∀ x,‖M x‖≤C)
    (hz:∀ x,(∫ t:ℝ,u t • M (x+t • v))=0):
    (∫ x:Momentum,actualLineConvolution v u f x • M x)=0:=by
  have hI : Integrable (fun z:ℝ×Momentum=>(u z.1*f (z.2-z.1 • v)) • M z.2)
      (volume.prod volume):=by
    apply ((actualLineConvolution_jointIntegrable v u f).norm.mul_const C).mono'
    · exact ((by fun_prop : Continuous (fun z:ℝ×Momentum=>(u z.1*f (z.2-z.1 • v)) • M z.2))).aestronglyMeasurable
    · exact Eventually.of_forall fun z=>by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hI' : Integrable (fun z:ℝ×Momentum=>f z.2 • (u z.1 • M (z.2+z.1 • v)))
      (volume.prod volume):=by
    have hP:Integrable (fun z:ℝ×Momentum=>‖u z.1‖*‖f z.2‖) (volume.prod volume):=
      u.integrable.norm.mul_prod f.integrable.norm
    apply (hP.mul_const C).mono'
    · exact ((by fun_prop:Continuous (fun z:ℝ×Momentum=>f z.2 • (u z.1 • M (z.2+z.1 • v))))).aestronglyMeasurable
    · exact Eventually.of_forall fun z=>by
        simp only [norm_smul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
  calc
    _ = ∫ x:Momentum,∫ t:ℝ,(u t*f (x-t • v)) • M x := by
      unfold actualLineConvolution
      simp_rw [integral_smul_const]
    _ = ∫ t:ℝ,∫ x:Momentum,(u t*f (x-t • v)) • M x := integral_integral_swap hI.swap
    _ = ∫ t:ℝ,∫ x:Momentum,f x • (u t • M (x+t • v)) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [←integral_add_right_eq_self (fun x:Momentum=>(u t*f (x-t • v)) • M x) (t • v)]
      apply integral_congr_ae
      filter_upwards with x
      rw [add_sub_cancel_right,smul_smul,mul_comm]
    _ = ∫ x:Momentum,∫ t:ℝ,f x • (u t • M (x+t • v)) := integral_integral_swap hI'
    _ = 0 := by
      simp_rw [integral_smul,hz,smul_zero,integral_zero]
#print axioms XuGap.actualLineConvolution_integral_zero
end XuGap
