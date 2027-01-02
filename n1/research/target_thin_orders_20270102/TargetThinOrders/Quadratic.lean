import TargetThinOrders.Shape

/-! A positive quadratic factor convolves coefficients two positions apart. The cross term needs two successive inward moves, except at the adjacent boundary. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter
open scoped Topology
variable {c : ℕ → ℝ} {t A : ℝ} {k : ℕ}
theorem Shape.cross (h : Shape c) {i j : ℕ} (hij : i ≤ j) :
    push (push c) i * c (j+2) ≤ c (i+2) * push (push c) j := by
  have hz := h.next.next
  rcases i with _ | (_|i)
  · rw [push,zero_mul]; exact mul_nonneg (h.nn _) (hz.nn _)
  · rw [push,push,zero_mul]; exact mul_nonneg (h.nn _) (hz.nn _)
  rcases j with _ | (_|j)
  · omega
  · omega
  change c i * c (j+2+2) ≤ c (i+2+2) * c j
  rcases lt_or_eq_of_le (show i ≤ j from by omega) with he|he
  · rcases eq_or_lt_of_le (show i+1 ≤ j from he) with e|e
    · subst j
      have ha := h.inward i (i+3) (by omega)
      rw [h.gap] at ha
      exact ha.trans (mul_nonneg (h.nn _) (h.nn _))
    · exact (h.inward i (j+2) (by omega)).trans (h.inward (i+2) j (by omega))
  · subst j
    exact le_of_eq (mul_comm _ _)

theorem Shape.off (h : Shape c) (i : ℕ) :
    push (push c) i * c (i+1) = 0 ∧ c i * push (push c) (i+1) = 0 := by
  rcases i with _ | (_|i)
  · simp [push]
  · simp [push, mul_comm (c 1), h.gap 0]
  · exact ⟨h.three i, (mul_comm _ _).trans (h.gap (i+1))⟩

end
end TargetThinOrders

#print axioms TargetThinOrders.Shape.cross
#print axioms TargetThinOrders.Shape.off
