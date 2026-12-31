import ThermalWords.AbsoluteWeights

/-! A linear range factor is absorbed by the geometric weights. The second estimate preserves an exponential tail. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open ThermalWords
variable {k : ℕ}

def fading : ℝ := 15/16

theorem range_step {r C : ℝ} (hr : 0 ≤ r) (h : r*((k:ℝ)+2) ≤ (k:ℝ)+1)
    (b : r^k * ((k:ℝ)+1) ≤ C) : r^(k+1) * (((k+1:ℕ):ℝ)+1) ≤ C := by
  rw [pow_succ, mul_assoc, Nat.cast_add, Nat.cast_one, add_assoc]
  norm_num
  exact le_trans (mul_le_mul_of_nonneg_left h (pow_nonneg hr k)) b

theorem range_weight (k : ℕ) : radius^k * ((k:ℝ)+1) ≤ 4 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases h : 6 ≤ k
    · exact range_step (by norm_num [radius]) (by
        have t : (6:ℝ) ≤ k := by exact_mod_cast h
        unfold radius
        linarith) ih
    · interval_cases k <;> norm_num [radius]

theorem range_tail (k : ℕ) : radius^k * ((k:ℝ)+1) ≤ 8 * fading^k := by
  have b : (14/15:ℝ)^k * ((k:ℝ)+1) ≤ 8 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      by_cases h : 13 ≤ k
      · exact range_step (by norm_num) (by
          have t : (13:ℝ) ≤ k := by exact_mod_cast h
          linarith) ih
      · interval_cases k <;> norm_num
  rw [show radius = 14/15*fading by norm_num [radius,fading],mul_pow,mul_right_comm]
  exact mul_le_mul_of_nonneg_right b (pow_nonneg (by norm_num [fading]) _)

#print axioms BoundaryWords.fading
#print axioms BoundaryWords.range_step
#print axioms BoundaryWords.range_weight
#print axioms BoundaryWords.range_tail

end BoundaryWords
end
