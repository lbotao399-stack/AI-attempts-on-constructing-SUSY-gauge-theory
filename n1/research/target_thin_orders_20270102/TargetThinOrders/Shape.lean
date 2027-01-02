import TargetMassCoefficients.Positive

/-! A two-step form of log concavity that allows a zero root of arbitrary multiplicity. Adjacent orders cannot both contribute on one field. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter
open scoped Topology
variable {c : ℕ → ℝ} {t A : ℝ} {k : ℕ}
structure Shape (c : ℕ → ℝ) : Prop where
  nn : ∀ j, 0 ≤ c j
  gap : ∀ j, c j * c (j+1) = 0
  inward : ∀ i j, i ≤ j → c i * c (j+2) ≤ c (i+2) * c j

def push (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => c j

theorem single (a : ℝ) (h : 0 ≤ a) : Shape (fun i => if i = 0 then a else 0) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    split <;> first | assumption | exact le_rfl
  · intro j
    simp
  · intro i j _
    simp

theorem Shape.next (h : Shape c) : Shape (push c) := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|j)
    · exact le_rfl
    · exact h.nn j
  · rintro (_|j)
    · simp [push]
    · exact h.gap j
  · rintro (_|i) j hij
    · rw [push,zero_mul]
      refine mul_nonneg (h.nn 1) ?_
      cases j with
      | zero => exact le_rfl
      | succ k => exact h.nn k
    · cases j with
      | zero => omega
      | succ k => exact h.inward i k (by omega)

theorem Shape.three (h : Shape c) (i : ℕ) : c i * c (i+3) = 0 := by
  refine le_antisymm ?_ (mul_nonneg (h.nn _) (h.nn _))
  have a := h.inward i (i+1) (by omega)
  rw [mul_comm (c (i+2)), h.gap] at a
  exact a

end
end TargetThinOrders

#print axioms TargetThinOrders.Shape
#print axioms TargetThinOrders.push
#print axioms TargetThinOrders.single
#print axioms TargetThinOrders.Shape.next
#print axioms TargetThinOrders.Shape.three
