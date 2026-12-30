import SelectedSector.OneFieldError

/-! One thermal field, Occupied screening (6)–(8). The signed
increments are summed first. The endpoint logarithms differ by
n log L even when the reference side depends on the period. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000


theorem thermal_sum (n : ℕ) {L b C E : ℝ} (hL : 2 ≤ L) (hb : 1 ≤ b) (hE : 0 ≤ E)
    (u J : ℕ → ℝ)
    (bounded : ∀ j ≤ n, |J j - 2/(3 * Real.pi^2) * Real.log (b * L^j)| ≤ C)
    (step : ∀ j < n, |J j + u j - J (j+1)| ≤
      E * ((1 + Real.log (b * L^j)) / (b * L^j))) :
    |(∑ j ∈ Finset.range n, u j) - n * (2 * Real.log L / (3 * Real.pi^2))| ≤
      2*C + 8*E := by
  have h : ∀ j < n, (2:ℝ)^j ≤ b * L^j := by
    intro j _
    exact (pow_le_pow_left₀ (by norm_num) hL _).trans
      (le_mul_of_one_le_left (by positivity) hb)
  have hsum : |∑ j ∈ Finset.range n, (J j + u j - J (j+1))| ≤ E*8 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun j hj => step j (Finset.mem_range.mp hj))).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (response_sum n h) hE
  have he : (∑ j ∈ Finset.range n, (J j + u j - J (j+1))) =
      (∑ j ∈ Finset.range n, u j) - (J n - J 0) := by
    simp_rw [show ∀ j, J j + u j - J (j+1) = u j - (J (j+1) - J j) by intro j; ring]
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub]
  rw [he] at hsum
  have h₀ := bounded 0 (Nat.zero_le _)
  have hn := bounded n le_rfl
  rw [pow_zero,mul_one] at h₀
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hn
  rw [show (∑ j ∈ Finset.range n, u j) - n * (2 * Real.log L / (3 * Real.pi^2)) =
      ((∑ j ∈ Finset.range n, u j) - (J n - J 0)) +
        (J n - 2/(3 * Real.pi^2)*(Real.log b + n*Real.log L)) -
        (J 0 - 2/(3 * Real.pi^2)*Real.log b) by ring]
  rw [abs_le] at hsum h₀ hn ⊢
  constructor <;> linarith

#print axioms XuGap.SelectedSector.thermal_sum
end XuGap.SelectedSector
