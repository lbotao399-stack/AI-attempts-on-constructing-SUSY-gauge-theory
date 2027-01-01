import ThermalWords.CircleSum

/-! On the admitted squared spectral interval the uniform error is 4(7/8)^(d+1). The largest frequency is d. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SignScalarU01
open Finset HasAntidiagonal
open scoped ComplexConjugate
variable {z : ℂ} {q : ℝ} {d i j : ℕ}

def coordinate (x : ℝ) := (113/4 - x^2) / 28

theorem on_segment {x : ℝ} (hl : 1/4 ≤ x^2) (hu : x^2 ≤ 199/4) :
    (coordinate x)^2 ≤ 1 := by
  have a : -1 ≤ coordinate x := by unfold coordinate; linarith
  have b : coordinate x ≤ 1 := by unfold coordinate; linarith
  nlinarith

theorem unit_lift (t : ℝ) (h : t^2 ≤ 1) : ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = t := by
  refine ⟨⟨t,Real.sqrt (1-t^2)⟩,?_,rfl⟩
  rw [Complex.norm_def,Complex.normSq_apply]
  dsimp only
  rw [← sq,← sq,Real.sq_sqrt (sub_nonneg.mpr h),add_sub_cancel,Real.sqrt_one]

theorem root_distance (h : ‖z‖ = 1) {x : ℝ} (he : z.re = coordinate x) :
    4 * ‖1 - (radius:ℂ)*z‖ = |x| := by
  have hq := Complex.sq_norm z
  rw [h,Complex.normSq_apply] at hq
  have hr : (4 * ‖1 - (radius:ℂ)*z‖)^2 = |x|^2 := by
    rw [mul_pow,Complex.sq_norm,Complex.normSq_apply,sq_abs]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,radius]
    unfold coordinate at he
    nlinarith
  nlinarith [abs_nonneg x,norm_nonneg (1 - (radius:ℂ)*z)]

theorem scalar_error {x : ℝ} (hl : 1/4 ≤ x^2) (hu : x^2 ≤ 199/4) (d : ℕ) :
    |scalarCut d (coordinate x) - abs x| ≤ 4 * radius^(d+1) := by
  obtain ⟨z,hz,he⟩ := unit_lift _ (on_segment hl hu)
  have hr : ‖(radius:ℂ)*z‖ = radius := by
    rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num [radius])]
  rw [← he,sum_circle hz,← root_distance hz he,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_mul_of_nonneg_left (modulus_error hr (by norm_num [radius]) d) (by norm_num)

#print axioms ThermalWords.coordinate
#print axioms ThermalWords.on_segment
#print axioms ThermalWords.unit_lift
#print axioms ThermalWords.root_distance
#print axioms ThermalWords.scalar_error

end ThermalWords
end
