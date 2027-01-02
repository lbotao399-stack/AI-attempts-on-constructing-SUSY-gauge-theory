import InteriorJets.Compact

/-! Rescale just one Gaussian vector block. The restriction has operator norm at most the inverse radius for every ambient dimension. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
open scoped ContDiff
variable {ι χ J : Type} [Fintype ι] [Fintype χ] (coord : J × χ ↪ ι)
    (j : J) {R a b : ℝ} (pr : 0 < R)

def block (R : ℝ) : (ι → ℝ) →L[ℝ] (χ → ℝ) :=
  R⁻¹ • ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (coord (j,i)))

include pr in
theorem block_norm : ‖block coord j R‖ ≤ R⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr pr.le) (fun v => ?_)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖R⁻¹ * v (coord (j,i))‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr pr.le)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v _) (inv_nonneg.mpr pr.le)

omit [Fintype ι] in
include pr in
theorem scale (v : ι → ℝ) :
    radial coord (a*R) (b*R) j v = fixed a b (block coord j R v) := by
  unfold fixed radial
  congr 1
  change ((b*R)^2 - ∑ i, (v (coord (j,i)))^2)/((b*R)^2 - (a*R)^2) =
    (b^2 - ∑ i, (R⁻¹*v (coord (j,i)))^2)/(b^2 - a^2)
  simp only [mul_pow,inv_pow,← Finset.mul_sum]
  rw [← sub_mul,div_mul_eq_div_div,div_right_comm,div_eq_inv_mul _ (R^2)]
  congr 1
  field_simp

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.block
#print axioms XuGap.InteriorJets.block_norm
#print axioms XuGap.InteriorJets.scale
