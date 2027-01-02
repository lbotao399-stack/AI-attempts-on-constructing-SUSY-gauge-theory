import TargetThinAnnihilator.StencilCount

/-! A fixed label list at bounded radii has a support count uniform in the actual period and mesh. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
variable {α : Type*} (t : α → ℕ) (x : α → Lattice N)
theorem population {d : ℕ} (w : List α) (hd : ∀ i ∈ w, t i ≤ d) :
    (marked t x w).card ≤ w.length * (12 * (2*d + 1)^4) := by
  induction w with
  | nil => simp [marked, region]
  | cons a w ih =>
    have ha : (balls t x a).toFinset.card ≤ 12 * (2*d+1)^4 := by
      exact (ball_card (t a) (x a)).trans (by gcongr; exact hd a (.head _))
    have hh := ih fun i hi => hd i (.tail _ hi)
    rw [marked, region_cons, List.toFinset_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ha hh)

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.population
