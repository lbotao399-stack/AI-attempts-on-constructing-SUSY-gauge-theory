import SignedRows.LayerTotal

/-! In the input units of the original exterior weight, every letter gains the inverse third power of the square root of the blocking length. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
variable {h R a q : ℝ}

theorem letter_scale (p : 0 < R) (cap : R^3 ≤ h) (a : ℝ) (q : ℝ) :
    (1-Real.exp (-(1:ℝ)/4))⁻¹ * (Real.sqrt (1+q^2)*(1+h*(a/R^3))) / h ≤
    (1-Real.exp (-(1:ℝ)/4))⁻¹ * Real.sqrt (1+q^2)*(1+a) / R^3 := by
  have h0 := lt_of_lt_of_le (pow_pos p 3) cap
  rw [← mul_assoc, mul_div_assoc, mul_div_assoc]
  have e : 0 < 1-Real.exp (-(1:ℝ)/4) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_div, mul_div_cancel_left₀ _ h0.ne',add_div]
  exact add_le_add_left (one_div_le_one_div_of_le (pow_pos p _) cap) _

theorem input_scale {Ω I : Type} {n : I → ℕ} (f : Ω → I → ℂ) {B : ℝ}
    (p : 0 < R) (cap : R^3 ≤ h) (nn : 0 ≤ a)
    (cost : ∀ x (t : Finset I), ∑ i ∈ t, ‖f x i‖ *
      ((1-Real.exp (-(1:ℝ)/4))⁻¹ * Real.sqrt (1+q^2)*(1+a) / R^3)^(n i) ≤ B)
    (x : Ω) (t : Finset I) :
    ∑ i ∈ t, ‖f x i‖ *
      ((1-Real.exp (-(1:ℝ)/4))⁻¹ * (Real.sqrt (1+q^2)*(1+h*(a/R^3))) / h)^(n i) ≤ B := by
  have h0 := lt_of_lt_of_le (pow_pos p 3) cap
  have e : 0 < 1-Real.exp (-(1:ℝ)/4) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  exact (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (letter_scale p cap a q) _) (norm_nonneg _)).trans (cost x t)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.letter_scale
#print axioms XuGap.SignedRows.input_scale
