import Mathlib

/-! Compare the Taylor tail term by term with the full exponential
at twice the radius. The estimate is absolute in the disk and
relative on the nonnegative ray. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open Finset

theorem exponential_sum_le {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    (∑ k ∈ range K, x^k / k.factorial) ≤ Real.exp x := by
  have s := NormedSpace.expSeries_div_hasSum_exp ℝ x
  rw [←Real.exp_eq_exp_ℝ] at s
  apply sub_nonneg.mp
  exact ge_of_tendsto' ((hasSum_nat_add_iff' K).mpr s) fun _ =>
    sum_nonneg fun _ _ => div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)

theorem exponential_tail (z : ℂ) (K : ℕ) :
    (2:ℝ)^K * ‖Complex.exp z - ∑ k ∈ range K, z^k / k.factorial‖ ≤
      Real.exp (2*‖z‖) := by
  have s := NormedSpace.expSeries_div_hasSum_exp ℂ z
  have v := NormedSpace.expSeries_div_hasSum_exp ℝ (2*‖z‖)
  rw [←Complex.exp_eq_exp_ℂ] at s
  rw [←Real.exp_eq_exp_ℝ] at v
  have h := ((hasSum_nat_add_iff' K).mpr s).mul_left ((2:ℂ)^K)
  have b := (hasSum_nat_add_iff' K).mpr v
  have price := h.norm_le_of_bounded b (by
    intro i
    rw [norm_mul,norm_pow,norm_div,norm_pow,Complex.norm_natCast,
      Complex.norm_ofNat,mul_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)) (by positivity))
      (Nat.cast_nonneg _))
  rw [norm_mul,norm_pow,Complex.norm_ofNat] at price
  exact price.trans (sub_le_self _ (sum_nonneg fun i _ => by positivity))

theorem exponential_relative {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    (2:ℝ)^K * (Real.exp x - ∑ k ∈ range K, x^k / k.factorial) ≤
      Real.exp x * Real.exp x := by
  have h := exponential_tail x K
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,two_mul,Real.exp_add] at h
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : Complex.exp x - (∑ k ∈ range K, (x:ℂ)^k / k.factorial) =
      ((Real.exp x - ∑ k ∈ range K, x^k / k.factorial : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

#print axioms XuGap.SelectedSector.exponential_sum_le
#print axioms XuGap.SelectedSector.exponential_tail
#print axioms XuGap.SelectedSector.exponential_relative
end XuGap.SelectedSector
