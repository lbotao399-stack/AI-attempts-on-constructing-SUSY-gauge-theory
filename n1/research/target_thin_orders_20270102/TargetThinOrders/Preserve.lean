import TargetThinOrders.Quadratic

/-! The polynomial argument can now use a factor of degree two, including a double zero at the origin. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter
open scoped Topology
variable {c : ℕ → ℝ} {t A : ℝ} {k : ℕ}
theorem Shape.factor (h : Shape c) {a : ℝ} (ha : 0 ≤ a) :
    Shape (fun j => push (push c) j + a * c j) := by
  have hz := h.next.next
  constructor
  · intro j
    exact add_nonneg (hz.nn _) (mul_nonneg ha (h.nn _))
  · intro j
    rcases h.off j with ⟨h₁,h₂⟩
    linear_combination hz.gap j + a*h₁ + a*h₂ + a^2*h.gap j
  · intro i j hij
    have hz' := hz.inward i j hij
    have hx := h.cross hij
    change push (push c) i * c j ≤ c i * push (push c) j at hz'
    change (push (push c) i + a * c i) * (c j + a*c (j+2)) ≤
      (c i + a * c (i+2)) * (push (push c) j + a * c j)
    linear_combination hz' + a*hx + a^2*h.inward i j hij

theorem Shape.tilt (h : Shape c) (t : ℝ) (ht : 0 ≤ t) :
    Shape (fun j => c j * t^j) := by
  constructor
  · intro j; exact mul_nonneg (h.nn _) (pow_nonneg ht _)
  · intro j
    rw [mul_mul_mul_comm, h.gap, zero_mul]
  · intro i j hij
    rw [mul_mul_mul_comm, mul_mul_mul_comm (c (i+2)), ← pow_add, ← pow_add,
      show i+(j+2) = i+2+j by omega]
    exact mul_le_mul_of_nonneg_right (h.inward i j hij) (pow_nonneg ht _)

end
end TargetThinOrders

#print axioms TargetThinOrders.Shape.factor
#print axioms TargetThinOrders.Shape.tilt
