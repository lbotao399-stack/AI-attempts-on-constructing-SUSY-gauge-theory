import XuGap.WardGramFourth

/-!
# The two trace tests are equivalent up to the sharp factor eight
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardGram

theorem fourth_scalar {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (y / (x+y))^4 ≤ y^4 / (x^4+y^4) ∧
    y^4 / (x^4+y^4) ≤ 8 * (y / (x+y))^4 := by
  have h₁ : x^4+y^4 ≤ (x+y)^4 := by
    rw [show (x+y)^4 = x^4+y^4 + 4*x^3*y + 6*x^2*y^2 + 4*x*y^3 by ring]
    exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))
  have h₂ : (x+y)^4 ≤ 8 * (x^4+y^4) := by
    rw [show 8 * (x^4+y^4) = (x+y)^4 +
      (x-y)^2 * (7*x^2+10*x*y+7*y^2) by ring]
    exact le_add_of_nonneg_right (by positivity)
  rw [div_pow]
  refine ⟨div_le_div_of_nonneg_left (by positivity) (by positivity) h₁,?_⟩
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ y^4)).trans_eq (by ring)

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (t : ℝ)

theorem trace_sandwich (ht : 0 < t) :
    energy (resolvent A t ^ 2) ≤ count A 4 t ∧
    count A 4 t ≤ 8 * energy (resolvent A t ^ 2) := by
  have h (i : I) := fourth_scalar (levels_nonneg A i) (pow_pos ht 2)
  rw [fourth_trace _ _ ht,count,Finset.mul_sum]
  simp only [fraction,band,pow_one,mul_one,pow_mul t 2 4]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

#print axioms XuGap.WardGram.fourth_scalar
#print axioms XuGap.WardGram.trace_sandwich

end XuGap.WardGram
