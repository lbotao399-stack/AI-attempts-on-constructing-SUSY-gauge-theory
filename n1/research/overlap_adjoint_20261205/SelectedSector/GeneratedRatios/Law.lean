import GeneratedRatios.Precision

/-! Exact identification of the signed density and the inherited normalized law at the physical real coupling. -/
namespace XuGap.GeneratedRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C Q : Matrix ι ι ℝ}
  {β : ℂ} {g K s : ℝ}

theorem real_density (Q : Matrix ι ι ℝ) (hg : 0 < g) (z : ι → ℝ) :
    originalJoinedDensity944 (g^2 • Q) (((g^2)⁻¹ : ℝ) : ℂ) z =
      ((Real.exp (-originalRealQuadratic944 Q z/2)/originalGaussianPartition944 Q : ℝ) : ℂ) := by
  rw [originalJoinedDensity944,real_exp _ hg,real_partition _ hg,Complex.ofReal_div]

theorem real_measure (p : Q.PosDef) (hg : 0 < g) :
    volume.withDensity (fun z =>
      ENNReal.ofReal ‖originalJoinedDensity944 (g^2 • Q) (((g^2)⁻¹ : ℝ) : ℂ) z‖) =
        originalGaussianMeasure944 Q := by
  have v := originalGaussianPartitionPositive944 Q p
  rw [originalGaussianMeasure944,← withDensity_smul _ (ActiveLaw.density_measurable _)]
  congr 1
  funext z
  rw [real_density _ hg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos v,Pi.smul_apply,smul_eq_mul,originalGaussianDensity944,
    div_eq_mul_inv,mul_comm]

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.real_density
#print axioms XuGap.GeneratedRatios.real_measure
