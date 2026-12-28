import XuGap.MagneticJointProjection947
namespace XuGap.MagneticBoundedKernel947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
open XuGap.MagneticKernelProjection947 XuGap.MagneticLandauFubini947 XuGap.MagneticLandauFiniteFubini947 XuGap.MagneticJointProjection947

variable {X Y I J:Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I] [Fintype J]
variable (μ:Measure X) (ν:Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem left_measurable (ψ:I→X→ℂ) (hψ:∀ i,Measurable (ψ i))
    (f:X×Y→ℂ) (hf:Measurable f) :
    Measurable (leftGroundFinite μ ψ f) := by
  have hi (i:I) : Measurable (fun z:X×Y=>star (ψ i z.1)*f z) :=
    (continuous_star.measurable.comp ((hψ i).comp measurable_fst)).mul hf
  have hcoef (i:I) : Measurable (fun y=>∫ x,star (ψ i x)*f (x,y) ∂μ) :=
    (hi i).stronglyMeasurable.integral_prod_left'.measurable
  unfold leftGroundFinite groundLeft
  exact Finset.measurable_sum _ (fun i _=>((hψ i).comp measurable_fst).mul ((hcoef i).comp measurable_snd))

omit [MeasurableSpace Y] [IsFiniteMeasure ν] in
theorem left_bound (ψ:I→X→ℂ) (f:X×Y→ℂ)
    (C A:ℝ) (hC:0≤C)
    (hbψ:∀ i x,‖ψ i x‖≤C) (hbf:∀ z,‖f z‖≤A)
    (z:X×Y) :
    ‖leftGroundFinite μ ψ f z‖≤(Fintype.card I:ℝ)*(C*(C*A*μ.real Set.univ)) := by
  unfold leftGroundFinite
  calc
    _ ≤ ∑ i, ‖groundLeft μ (ψ i) f z‖ := norm_sum_le _ _
    _ ≤ ∑ _i:I, C*(C*A*μ.real Set.univ) := by
      apply Finset.sum_le_sum
      intro i hi
      unfold groundLeft
      rw [norm_mul]
      have hc : ‖∫ x,star (ψ i x)*f (x,z.2) ∂μ‖≤C*A*μ.real Set.univ := by
        apply norm_integral_le_of_norm_le_const
        filter_upwards [] with x
        rw [norm_mul,norm_star]
        exact mul_le_mul (hbψ i x) (hbf (x,z.2)) (norm_nonneg _) hC
      exact mul_le_mul (hbψ i z.1) hc (norm_nonneg _) hC
    _ = _ := by simp

omit [IsFiniteMeasure μ] in
theorem right_measurable (χ:J→Y→ℂ) (hχ:∀ j,Measurable (χ j))
    (f:X×Y→ℂ) (hf:Measurable f) :
    Measurable (rightGroundFinite ν χ f) := by
  have hi (j:J) : Measurable (fun z:X×Y=>star (χ j z.2)*f z) :=
    (continuous_star.measurable.comp ((hχ j).comp measurable_snd)).mul hf
  have hcoef (j:J) : Measurable (fun x=>∫ y,star (χ j y)*f (x,y) ∂ν) :=
    (hi j).stronglyMeasurable.integral_prod_right'.measurable
  unfold rightGroundFinite groundRight
  exact Finset.measurable_sum _ (fun j _=>((hχ j).comp measurable_snd).mul ((hcoef j).comp measurable_fst))

omit [MeasurableSpace X] [IsFiniteMeasure μ] in
theorem right_bound (χ:J→Y→ℂ) (f:X×Y→ℂ)
    (C A:ℝ) (hC:0≤C)
    (hbχ:∀ j y,‖χ j y‖≤C) (hbf:∀ z,‖f z‖≤A)
    (z:X×Y) :
    ‖rightGroundFinite ν χ f z‖≤(Fintype.card J:ℝ)*(C*(C*A*ν.real Set.univ)) := by
  unfold rightGroundFinite
  calc
    _ ≤ ∑ j, ‖groundRight ν (χ j) f z‖ := norm_sum_le _ _
    _ ≤ ∑ _j:J, C*(C*A*ν.real Set.univ) := by
      apply Finset.sum_le_sum
      intro j hj
      unfold groundRight
      rw [norm_mul]
      have hc : ‖∫ y,star (χ j y)*f (z.1,y) ∂ν‖≤C*A*ν.real Set.univ := by
        apply norm_integral_le_of_norm_le_const
        filter_upwards [] with y
        rw [norm_mul,norm_star]
        exact mul_le_mul (hbχ j y) (hbf (z.1,y)) (norm_nonneg _) hC
      exact mul_le_mul (hbχ j z.2) hc (norm_nonneg _) hC
    _ = _ := by simp

end
end XuGap.MagneticBoundedKernel947
#print axioms XuGap.MagneticBoundedKernel947.left_measurable
#print axioms XuGap.MagneticBoundedKernel947.left_bound
#print axioms XuGap.MagneticBoundedKernel947.right_measurable
#print axioms XuGap.MagneticBoundedKernel947.right_bound
