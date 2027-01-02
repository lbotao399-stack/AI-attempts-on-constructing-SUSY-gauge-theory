import TargetThinPolynomials.Framed
import TargetThinAnnihilator.Readings

/-! The degree and cost of a product are computed in its original order. A repeated slot incurs its full cost every time. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
theorem costs.ordered {α : Type*} (w : List α) {F : α → Observable N}
    {d : α → ℕ} {b : α → ℝ} (h : ∀ a ∈ w, costs (d a) (b a) (F a)) :
    costs (w.map d).sum (w.map b).prod (fun U => (w.map fun i => F i U).prod) := by
  induction w with
  | nil => exact costs.one
  | cons a w ih =>
    exact (h a List.mem_cons_self).mul (ih (fun j hj => h j (.tail a hj)))

theorem costs.original {α : Type*} {w : List α} {F : α → Observable N}
    {d : α → ℕ} {b : α → ℝ} (h : ∀ a ∈ w, costs (d a) (b a) (F a)) :
    costs (w.map d).sum (w.map b).prod (originalProduct F w 1 1) := by
  have e : originalProduct F w 1 1 = fun U => (w.map fun i => F i U).prod := by
    funext U
    simp [originalProduct]
  rw [e]
  exact costs.ordered _ h

theorem costs.letters {α : Type*} {w : List α} {F : α → Observable N}
    {d : α → ℕ} {b : α → ℝ} (h : ∀ a ∈ w, costs (d a) (b a) (F a)) :
    0 ≤ (w.map b).prod := (costs.original h).nonneg

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.costs.ordered
#print axioms TargetThinPolynomials.costs.original
#print axioms TargetThinPolynomials.costs.letters
